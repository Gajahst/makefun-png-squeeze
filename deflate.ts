// A small optimal-parsing deflate (in the manner of zopfli), written for this entry.
// 1. Hash-chain match finder records, for every position, the matches that grow in length as distance grows.
// 2. A shortest-path parse over a bit-cost model, re-run a few times with the costs of the previous parse.
// 3. The symbol stream is cut into blocks, neighbours merged while that saves bits, each block written with
//    its own dynamic Huffman codes. Output is a complete zlib stream (header, deflate data, Adler-32).
// Everything is deterministic and bounded by work counts, never by the clock.

const LBASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEXT = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DBASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DEXT = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const CLORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

// length -> symbol index (0..28), distance -> code (0..29)
const LSYM = new Uint8Array(259);
for (let s = 0; s < 29; s++) for (let l = LBASE[s]; l < (s < 28 ? LBASE[s + 1] : 259); l++) LSYM[l] = s;
LSYM[258] = 28;
function dcode(d: number): number {
  let lo = 0, hi = 29;
  while (lo < hi) { const m = (lo + hi + 1) >> 1; if (DBASE[m] <= d) lo = m; else hi = m - 1; }
  return lo;
}
const DCODE_SMALL = new Uint8Array(32769);
for (let d = 1; d <= 32768; d++) DCODE_SMALL[d] = dcode(d);

// ---------- Huffman code lengths, limited to maxBits ----------
function huffLengths(freq: ArrayLike<number>, n: number, maxBits: number): Uint8Array {
  const lens = new Uint8Array(n);
  let f = Array.from({ length: n }, (_, i) => freq[i]);
  for (;;) {
    const syms: number[] = [];
    for (let i = 0; i < n; i++) if (f[i] > 0) syms.push(i);
    if (syms.length === 0) return lens;
    if (syms.length === 1) { lens[syms[0]] = 1; return lens; }
    // two-queue Huffman over sorted leaves
    syms.sort((a, b) => f[a] - f[b] || a - b);
    const m = syms.length;
    const wt = new Float64Array(2 * m), par = new Int32Array(2 * m);
    for (let i = 0; i < m; i++) wt[i] = f[syms[i]];
    let li = 0, ni = m, nEnd = m;
    const pick = () => (li < m && (ni >= nEnd || wt[li] <= wt[ni]) ? li++ : ni++);
    while (nEnd < 2 * m - 1) {
      const a = pick(), b = pick();
      wt[nEnd] = wt[a] + wt[b]; par[a] = nEnd; par[b] = nEnd; nEnd++;
    }
    const depth = new Int32Array(2 * m);
    let over = false;
    for (let i = 2 * m - 3; i >= 0; i--) depth[i] = depth[par[i]] + 1;
    for (let i = 0; i < m; i++) { lens[syms[i]] = depth[i]; if (depth[i] > maxBits) over = true; }
    if (!over) return lens;
    f = f.map((v) => (v > 0 ? Math.max(1, v >> 1) : 0));
    lens.fill(0);
  }
}
function codesFromLengths(lens: Uint8Array): Uint16Array {
  const n = lens.length, blCount = new Uint16Array(16), next = new Uint16Array(16), codes = new Uint16Array(n);
  for (let i = 0; i < n; i++) blCount[lens[i]]++;
  blCount[0] = 0;
  let code = 0;
  for (let b = 1; b < 16; b++) { code = (code + blCount[b - 1]) << 1; next[b] = code; }
  for (let i = 0; i < n; i++) {
    const l = lens[i];
    if (l) { let c = next[l]++, r = 0; for (let k = 0; k < l; k++) { r = (r << 1) | (c & 1); c >>= 1; } codes[i] = r; }
  }
  return codes;
}

// ---------- bit writer ----------
class Bits {
  buf: Uint8Array; pos = 0; acc = 0; n = 0;
  constructor(cap: number) { this.buf = new Uint8Array(cap); }
  put(v: number, bits: number) {
    this.acc |= v << this.n; this.n += bits;
    while (this.n >= 8) {
      if (this.pos >= this.buf.length) { const nb = new Uint8Array(this.buf.length * 2); nb.set(this.buf); this.buf = nb; }
      this.buf[this.pos++] = this.acc & 255; this.acc >>>= 8; this.n -= 8;
    }
  }
  flush() { if (this.n > 0) this.put(0, 8 - this.n); }
}

// ---------- symbol stream: litlen value (0..255 literal, or length 3..258 as 256+len) and distance ----------
type Stream = { lit: Uint16Array; dist: Uint16Array; count: number };

export function blockStats(s: Stream, a: number, b: number, lf: Uint32Array, df: Uint32Array) {
  lf.fill(0); df.fill(0);
  for (let i = a; i < b; i++) {
    const v = s.lit[i];
    if (v < 256) lf[v]++;
    else { lf[257 + LSYM[v - 256]]++; df[DCODE_SMALL[s.dist[i]]]++; }
  }
  lf[256]++;
}
// code-length RLE for the block header
function rleLengths(all: Uint8Array): number[] {
  const out: number[] = []; // pairs: symbol, extra
  let i = 0;
  while (i < all.length) {
    const v = all[i]; let r = 1;
    while (i + r < all.length && all[i + r] === v) r++;
    let left = r;
    if (v === 0) {
      while (left >= 11) { const k = Math.min(138, left); out.push(18, k - 11); left -= k; }
      if (left >= 3) { out.push(17, left - 3); left = 0; }
    } else {
      out.push(v, 0); left--;
      while (left >= 3) { const k = Math.min(6, left); out.push(16, k - 3); left -= k; }
    }
    while (left > 0) { out.push(v, 0); left--; }
    i += r;
  }
  return out;
}
type Block = { ll: Uint8Array; dl: Uint8Array; hlit: number; hdist: number; rle: number[]; cl: Uint8Array; hclen: number; bits: number };
function planBlock(lf: Uint32Array, df: Uint32Array): Block {
  // keep both trees complete: at least two used symbols each
  const lf2 = Uint32Array.from(lf), df2 = Uint32Array.from(df);
  let nd = 0; for (let i = 0; i < 30; i++) if (df2[i]) nd++;
  if (nd === 0) { df2[0] = 1; df2[1] = 1; } else if (nd === 1) { if (df2[0]) df2[1] = 1; else df2[0] = 1; }
  const ll = huffLengths(lf2, 286, 15), dl = huffLengths(df2, 30, 15);
  let hlit = 286; while (hlit > 257 && ll[hlit - 1] === 0) hlit--;
  let hdist = 30; while (hdist > 1 && dl[hdist - 1] === 0) hdist--;
  const all = new Uint8Array(hlit + hdist); all.set(ll.subarray(0, hlit)); all.set(dl.subarray(0, hdist), hlit);
  const rle = rleLengths(all);
  const cf = new Uint32Array(19);
  for (let i = 0; i < rle.length; i += 2) cf[rle[i]]++;
  let nc = 0; for (let i = 0; i < 19; i++) if (cf[i]) nc++;
  if (nc === 1) { for (let i = 0; i < 19; i++) if (!cf[i]) { cf[i] = 1; break; } }
  const cl = huffLengths(cf, 19, 7);
  let hclen = 19; while (hclen > 4 && cl[CLORDER[hclen - 1]] === 0) hclen--;
  let bits = 3 + 5 + 5 + 4 + hclen * 3;
  for (let i = 0; i < rle.length; i += 2) { const s = rle[i]; bits += cl[s] + (s === 16 ? 2 : s === 17 ? 3 : s === 18 ? 7 : 0); }
  for (let i = 0; i < 286; i++) if (lf[i]) bits += lf[i] * (ll[i] + (i > 256 ? LEXT[i - 257] : 0));
  for (let i = 0; i < 30; i++) if (df[i]) bits += df[i] * (dl[i] + DEXT[i]);
  return { ll, dl, hlit, hdist, rle, cl, hclen, bits };
}
function writeBlock(w: Bits, s: Stream, a: number, b: number, blk: Block, last: boolean) {
  w.put(last ? 1 : 0, 1); w.put(2, 2);
  w.put(blk.hlit - 257, 5); w.put(blk.hdist - 1, 5); w.put(blk.hclen - 4, 4);
  for (let i = 0; i < blk.hclen; i++) w.put(blk.cl[CLORDER[i]], 3);
  const cc = codesFromLengths(blk.cl);
  for (let i = 0; i < blk.rle.length; i += 2) {
    const sy = blk.rle[i], ex = blk.rle[i + 1];
    w.put(cc[sy], blk.cl[sy]);
    if (sy === 16) w.put(ex, 2); else if (sy === 17) w.put(ex, 3); else if (sy === 18) w.put(ex, 7);
  }
  const lc = codesFromLengths(blk.ll), dc = codesFromLengths(blk.dl);
  for (let i = a; i < b; i++) {
    const v = s.lit[i];
    if (v < 256) { w.put(lc[v], blk.ll[v]); continue; }
    const len = v - 256, ls = LSYM[len], d = s.dist[i], dsy = DCODE_SMALL[d];
    w.put(lc[257 + ls], blk.ll[257 + ls]);
    if (LEXT[ls]) w.put(len - LBASE[ls], LEXT[ls]);
    w.put(dc[dsy], blk.dl[dsy]);
    if (DEXT[dsy]) w.put(d - DBASE[dsy], DEXT[dsy]);
  }
  w.put(lc[256], blk.ll[256]);
}

// ---------- match finder ----------
type Matches = { start: Uint32Array; len: Uint16Array; dist: Uint16Array };
export function findMatches(data: Uint8Array, maxChain: number, row = 0, bpp = 1, nice = 258): Matches {
  const n = data.length, WS = 32768, WM = WS - 1;
  const special: number[] = [];
  for (const d of [1, bpp, 2 * bpp, row, row - bpp, row + bpp, 2 * row, 3 * row]) if (d > 0 && d <= WS && !special.includes(d)) special.push(d);
  // run[s][i]: how many bytes from i on repeat the bytes special[s] earlier (capped at 258)
  const runs = special.map((d) => {
    const r = new Uint16Array(n + 1);
    for (let i = n - 1; i >= d; i--) r[i] = data[i] === data[i - d] ? Math.min(258, r[i + 1] + 1) : 0;
    return r;
  });
  const cl = new Uint16Array(maxChain + special.length + 4), cd = new Uint16Array(maxChain + special.length + 4);
  const head = new Int32Array(1 << 16).fill(-1), prev = new Int32Array(WS).fill(-1);
  const start = new Uint32Array(n + 1);
  let cap = n + 1024, ml = new Uint16Array(cap), md = new Uint16Array(cap), k = 0;
  const hashAt = (i: number) => (Math.imul((data[i] << 16) | (data[i + 1] << 8) | data[i + 2], 0x9e3779b1) >>> 16);
  for (let i = 0; i < n; i++) {
    start[i] = k;
    if (i + 2 >= n) continue;
    const h = hashAt(i);
    const maxLen = Math.min(258, n - i);
    // candidates: the image's structural distances (previous pixels, rows above), then the hash chain
    let nc = 0, sBest = 0;
    for (let s = 0; s < special.length; s++) {
      const l = Math.min(maxLen, runs[s][i]);
      if (l >= 3) { cl[nc] = l; cd[nc] = special[s]; nc++; if (l > sBest) sBest = l; }
    }
    if (sBest < maxLen && sBest < nice) {
      let cand = head[h], chain = maxChain, best = 2;
      while (cand >= 0 && i - cand <= WS && chain-- > 0) {
        if (data[cand + best] === data[i + best] && data[cand] === data[i]) {
          let l = 0;
          while (l < maxLen && data[cand + l] === data[i + l]) l++;
          if (l > best) {
            cl[nc] = l; cd[nc] = i - cand; nc++; best = l;
            if (l >= maxLen) break;
          }
        }
        const nx = prev[cand & WM];
        if (nx >= cand) break;
        cand = nx;
      }
    }
    // keep the matches whose length grows with distance (insertion sort: a handful of candidates)
    for (let a = 1; a < nc; a++) {
      const L = cl[a], Dd = cd[a];
      let b = a - 1;
      while (b >= 0 && (cd[b] > Dd || (cd[b] === Dd && cl[b] < L))) { cl[b + 1] = cl[b]; cd[b + 1] = cd[b]; b--; }
      cl[b + 1] = L; cd[b + 1] = Dd;
    }
    let top = 2;
    for (let j = 0; j < nc; j++) {
      if (cl[j] > top) {
        if (k + 1 >= cap) { cap *= 2; const a = new Uint16Array(cap); a.set(ml); ml = a; const b = new Uint16Array(cap); b.set(md); md = b; }
        ml[k] = cl[j]; md[k] = cd[j]; k++; top = cl[j];
      }
    }
    prev[i & WM] = head[h]; head[h] = i;
  }
  start[n] = k;
  return { start, len: ml.subarray(0, k), dist: md.subarray(0, k) };
}

// ---------- optimal parse ----------
export function costTables(lf: Uint32Array, df: Uint32Array, litC: Float32Array, lenC: Float32Array, dC: Float32Array) {
  let lt = 0, dt = 0;
  for (let i = 0; i < 286; i++) lt += lf[i];
  for (let i = 0; i < 30; i++) dt += df[i];
  const lg = (f: number, t: number) => (f > 0 ? Math.log2(t / f) : Math.log2(t) + 1.5);
  for (let i = 0; i < 256; i++) litC[i] = lg(lf[i], lt);
  for (let l = 3; l <= 258; l++) { const s = LSYM[l]; lenC[l] = lg(lf[257 + s], lt) + LEXT[s]; }
  for (let c = 0; c < 30; c++) dC[c] = lg(df[c], dt || 1) + DEXT[c];
}
// lengths the parse tries: every length up to 18, then only the last length of each length symbol
const NEXTLEN = new Uint16Array(260);
for (let l = 3; l <= 258; l++) {
  let m = l + 1;
  if (m > 18) while (m < 258 && LSYM[m + 1] === LSYM[m]) m++;
  NEXTLEN[l] = m;
}
export function parse(data: Uint8Array, M: Matches, litC: Float32Array, lenC: Float32Array, dC: Float32Array): Stream {
  const n = data.length;
  const cost = new Float64Array(n + 1).fill(Infinity), bl = new Uint16Array(n + 1), bd = new Uint16Array(n + 1);
  const ms = M.start, mlen = M.len, mdist = M.dist, NL = NEXTLEN, DC = DCODE_SMALL;
  cost[0] = 0;
  for (let i = 0; i < n; i++) {
    const c0 = cost[i];
    const cl = c0 + litC[data[i]];
    if (cl < cost[i + 1]) { cost[i + 1] = cl; bl[i + 1] = 1; bd[i + 1] = 0; }
    let lo = 3;
    const eEnd = ms[i + 1];
    for (let e = ms[i]; e < eEnd; e++) {
      const L = mlen[e], d = mdist[e], base = c0 + dC[DC[d]];
      let l = lo;
      while (l < L) {
        const c = base + lenC[l], t = i + l;
        if (c < cost[t]) { cost[t] = c; bl[t] = l; bd[t] = d; }
        l = NL[l];
      }
      const c = base + lenC[L], t = i + L;
      if (c < cost[t]) { cost[t] = c; bl[t] = L; bd[t] = d; }
      lo = L + 1;
    }
  }
  // walk back
  let cnt = 0;
  for (let p = n; p > 0; p -= bl[p]) cnt++;
  const lit = new Uint16Array(cnt), dist = new Uint16Array(cnt);
  let q = cnt;
  for (let p = n; p > 0;) {
    const l = bl[p]; q--;
    if (l === 1) { lit[q] = data[p - 1]; dist[q] = 0; } else { lit[q] = 256 + l; dist[q] = bd[p]; }
    p -= l;
  }
  return { lit, dist, count: cnt };
}
export function greedy(data: Uint8Array, M: Matches): Stream {
  const n = data.length, lit = new Uint16Array(n), dist = new Uint16Array(n);
  let c = 0;
  for (let i = 0; i < n;) {
    const e = M.start[i + 1] - 1;
    if (e >= M.start[i]) { lit[c] = 256 + M.len[e]; dist[c] = M.dist[e]; c++; i += M.len[e]; }
    else { lit[c] = data[i]; dist[c] = 0; c++; i++; }
  }
  return { lit: lit.subarray(0, c), dist: dist.subarray(0, c), count: c };
}

// ---------- block splitting and output ----------
export function encode(s: Stream, chunk: number): { bytes: Uint8Array; bits: number } {
  const lf = new Uint32Array(286), df = new Uint32Array(30);
  const cuts: number[] = [];
  for (let a = 0; a < s.count; a += chunk) cuts.push(a);
  cuts.push(s.count);
  // merge neighbours while it saves bits
  let segs: { a: number; b: number; blk: Block }[] = [];
  for (let i = 0; i + 1 < cuts.length; i++) {
    blockStats(s, cuts[i], cuts[i + 1], lf, df);
    segs.push({ a: cuts[i], b: cuts[i + 1], blk: planBlock(lf, df) });
  }
  if (segs.length === 0) { blockStats(s, 0, 0, lf, df); segs.push({ a: 0, b: 0, blk: planBlock(lf, df) }); }
  for (let pass = 0; pass < 4; pass++) {
    const next: typeof segs = [];
    let changed = false;
    for (const sg of segs) {
      const last = next[next.length - 1];
      if (last) {
        blockStats(s, last.a, sg.b, lf, df);
        const m = planBlock(lf, df);
        if (m.bits < last.blk.bits + sg.blk.bits) { next[next.length - 1] = { a: last.a, b: sg.b, blk: m }; changed = true; continue; }
      }
      next.push(sg);
    }
    segs = next;
    if (!changed) break;
  }
  const w = new Bits(1 << 16);
  let bits = 0;
  segs.forEach((sg, i) => { writeBlock(w, s, sg.a, sg.b, sg.blk, i === segs.length - 1); bits += sg.blk.bits; });
  w.flush();
  return { bytes: w.buf.subarray(0, w.pos), bits };
}

function adler32(d: Uint8Array): number {
  let a = 1, b = 0;
  for (let i = 0; i < d.length;) {
    const e = Math.min(d.length, i + 5552);
    for (; i < e; i++) { a += d[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// iterations: parse passes after the greedy start; maxChain: match search depth;
// row and bpp: the filtered scanline length and bytes per pixel, used as extra match distances
export function zopfliLite(data: Uint8Array, iterations = 3, maxChain = 48, row = 0, bpp = 1, nice = 258): Uint8Array {
  const M = findMatches(data, maxChain, row, bpp, nice);
  const lf = new Uint32Array(286), df = new Uint32Array(30);
  const litC = new Float32Array(256), lenC = new Float32Array(259), dC = new Float32Array(30);
  let s = greedy(data, M);
  let best: Uint8Array | null = null;
  for (let it = 0; it < iterations; it++) {
    blockStats(s, 0, s.count, lf, df);
    costTables(lf, df, litC, lenC, dC);
    s = parse(data, M, litC, lenC, dC);
    for (const chunk of [2048, 8192]) {
      const { bytes } = encode(s, chunk);
      if (!best || bytes.length < best.length) best = bytes.slice();
    }
  }
  const out = new Uint8Array(best!.length + 6);
  out[0] = 0x78; out[1] = 0xda;
  out.set(best!, 2);
  const ad = adler32(data);
  out[out.length - 4] = ad >>> 24; out[out.length - 3] = (ad >>> 16) & 255; out[out.length - 2] = (ad >>> 8) & 255; out[out.length - 1] = ad & 255;
  return out;
}
