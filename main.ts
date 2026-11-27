// png-squeeze entry: re-encodes each stored screenshot as the smallest lossless PNG it can find.
// Steps per image: decode the stored PNG, reduce the colour type when that is lossless (palette, grey,
// drop alpha), try several row-filter plans, deflate each plan and keep the smallest file.
// Deterministic: no clock, no randomness, work-bounded search only.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { setFlagsFromString } from 'node:v8';
import { runInNewContext } from 'node:vm';
import { deflateSync, inflateSync, constants as Z } from 'node:zlib';
import { zopfliLite } from './deflate.ts';

// the sandbox allows 512 MB: collect each image's garbage before the next one starts (a no-op where unavailable)
let gc: () => void = () => {};
try {
  setFlagsFromString('--expose-gc');
  const g = runInNewContext('gc');
  if (typeof g === 'function') gc = g as () => void;
} catch { /* keep the no-op */ }

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// ---------- CRC + chunk writer ----------
const CRC = new Int32Array(256);
for (let n = 0; n < 256; n++) {
  let c = n;
  for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
  CRC[n] = c;
}
function crc32(buf: Uint8Array, start: number, end: number): number {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC[(c ^ buf[i]) & 255] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}
function chunk(type: string, data: Uint8Array): Buffer {
  const b = Buffer.alloc(12 + data.length);
  b.writeUInt32BE(data.length, 0);
  b.write(type, 4, 'latin1');
  b.set(data, 8);
  b.writeUInt32BE(crc32(b, 4, 8 + data.length), 8 + data.length);
  return b;
}

// ---------- decode the input PNG to RGBA ----------
function paeth(a: number, b: number, c: number): number {
  const p = a + b - c;
  const pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c);
  return pa <= pb && pa <= pc ? a : pb <= pc ? b : c;
}
function decode(buf: Buffer): { w: number; h: number; rgba: Uint8Array } {
  let p = 8, w = 0, h = 0, ct = 0;
  const idat: Buffer[] = [];
  while (p < buf.length) {
    const len = buf.readUInt32BE(p);
    const type = buf.toString('latin1', p + 4, p + 8);
    const data = buf.subarray(p + 8, p + 8 + len);
    if (type === 'IHDR') { w = data.readUInt32BE(0); h = data.readUInt32BE(4); ct = data[9]; }
    else if (type === 'IDAT') idat.push(data);
    p += 12 + len;
  }
  if (ct !== 6) throw new Error('expected RGBA input');
  const raw = inflateSync(Buffer.concat(idat));
  const bpp = 4, stride = w * bpp;
  const out = new Uint8Array(w * h * 4);
  for (let y = 0; y < h; y++) {
    const f = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1, dst = y * stride, prv = dst - stride;
    for (let x = 0; x < stride; x++) {
      const a = x >= bpp ? out[dst + x - bpp] : 0;
      const b = y > 0 ? out[prv + x] : 0;
      const c = x >= bpp && y > 0 ? out[prv + x - bpp] : 0;
      let v = raw[src + x];
      if (f === 1) v += a; else if (f === 2) v += b; else if (f === 3) v += (a + b) >> 1; else if (f === 4) v += paeth(a, b, c);
      out[dst + x] = v & 255;
    }
  }
  return { w, h, rgba: out };
}

// ---------- colour-type reduction ----------
type Plan = { ct: number; bpp: number; px: Uint8Array; plte?: Uint8Array; trns?: Uint8Array };
function reductions(w: number, h: number, rgba: Uint8Array): Plan[] {
  const n = w * h;
  let opaque = true, grey = true;
  for (let i = 0; i < n * 4; i += 4) {
    if (rgba[i + 3] !== 255) opaque = false;
    if (rgba[i] !== rgba[i + 1] || rgba[i] !== rgba[i + 2]) grey = false;
  }
  const plans: Plan[] = [];
  // palette when at most 256 distinct RGBA colours
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  const map = new Map<number, number>();
  for (let i = 0; i < n && map.size <= 256; i++) {
    const v = u32[i];
    map.set(v, (map.get(v) ?? 0) + 1);
  }
  if (map.size <= 256) {
    // transparent entries first so tRNS stays short, then by frequency
    const cols = [...map.entries()].sort((a, b) => {
      const aa = (a[0] >>> 24) === 255 ? 1 : 0, ba = (b[0] >>> 24) === 255 ? 1 : 0;
      return aa - ba || b[1] - a[1] || a[0] - b[0];
    }).map((e) => e[0]);
    const idx = new Map<number, number>();
    cols.forEach((c, i) => idx.set(c, i));
    const plte = new Uint8Array(cols.length * 3);
    let nt = 0;
    cols.forEach((c, i) => {
      plte[i * 3] = c & 255; plte[i * 3 + 1] = (c >>> 8) & 255; plte[i * 3 + 2] = (c >>> 16) & 255;
      if ((c >>> 24) !== 255) nt = i + 1;
    });
    const trns = new Uint8Array(nt);
    for (let i = 0; i < nt; i++) trns[i] = cols[i] >>> 24;
    const px = new Uint8Array(n);
    for (let i = 0; i < n; i++) px[i] = idx.get(u32[i])!;
    plans.push({ ct: 3, bpp: 1, px, plte, trns: nt ? trns : undefined });
  }
  if (grey && opaque) {
    const px = new Uint8Array(n);
    for (let i = 0; i < n; i++) px[i] = rgba[i * 4];
    plans.push({ ct: 0, bpp: 1, px });
  } else if (grey) {
    const px = new Uint8Array(n * 2);
    for (let i = 0; i < n; i++) { px[i * 2] = rgba[i * 4]; px[i * 2 + 1] = rgba[i * 4 + 3]; }
    plans.push({ ct: 4, bpp: 2, px });
  } else if (opaque) {
    const px = new Uint8Array(n * 3);
    for (let i = 0; i < n; i++) { px[i * 3] = rgba[i * 4]; px[i * 3 + 1] = rgba[i * 4 + 1]; px[i * 3 + 2] = rgba[i * 4 + 2]; }
    plans.push({ ct: 2, bpp: 3, px });
  } else {
    plans.push({ ct: 6, bpp: 4, px: rgba });
  }
  return plans;
}

// ---------- filtering ----------
function filterRow(f: number, px: Uint8Array, y: number, stride: number, bpp: number, out: Uint8Array, o: number) {
  const s = y * stride, pr = s - stride;
  out[o] = f;
  for (let x = 0; x < stride; x++) {
    const v = px[s + x];
    const a = x >= bpp ? px[s + x - bpp] : 0;
    const b = y > 0 ? px[pr + x] : 0;
    const c = x >= bpp && y > 0 ? px[pr + x - bpp] : 0;
    let r = v;
    if (f === 1) r = v - a; else if (f === 2) r = v - b; else if (f === 3) r = v - ((a + b) >> 1); else if (f === 4) r = v - paeth(a, b, c);
    out[o + 1 + x] = r & 255;
  }
}
// mode 0..4: fixed filter; 5: per-row minimum sum of absolute values;
// 6: per-row brute force, each row's filter picked by its real deflate size after the previous 32 KiB
function filterImage(p: Plan, w: number, h: number, mode: number): Uint8Array {
  const stride = w * p.bpp;
  const out = new Uint8Array(h * (stride + 1));
  const tmp = new Uint8Array(stride + 1);
  for (let y = 0; y < h; y++) {
    const o = y * (stride + 1);
    if (mode < 5) { filterRow(mode, p.px, y, stride, p.bpp, out, o); continue; }
    if (mode === 6) {
      const dict = out.subarray(Math.max(0, o - 32768), o);
      let bestLen = Infinity, bf = 0;
      for (let f = 0; f < 5; f++) {
        filterRow(f, p.px, y, stride, p.bpp, tmp, 0);
        const n = deflateSync(tmp, { level: 6, memLevel: 9, dictionary: dict.length ? dict : undefined }).length;
        if (n < bestLen) { bestLen = n; bf = f; }
      }
      filterRow(bf, p.px, y, stride, p.bpp, out, o);
      if ((y & 31) === 31) gc(); // each trial deflate holds zlib state until collected
      continue;
    }
    let best = Infinity, bf = 0;
    for (let f = 0; f < 5; f++) {
      filterRow(f, p.px, y, stride, p.bpp, tmp, 0);
      let s = 0;
      for (let x = 1; x <= stride; x++) { const v = tmp[x]; s += v < 128 ? v : 256 - v; }
      if (s < best) { best = s; bf = f; }
    }
    filterRow(bf, p.px, y, stride, p.bpp, out, o);
  }
  return out;
}

// ---------- assemble ----------
function writePng(w: number, h: number, p: Plan, z: Uint8Array): Buffer {
  const ihdr = Buffer.alloc(13);
  ihdr.writeUInt32BE(w, 0); ihdr.writeUInt32BE(h, 4);
  ihdr[8] = 8; ihdr[9] = p.ct; ihdr[10] = 0; ihdr[11] = 0; ihdr[12] = 0;
  const parts = [Buffer.from([137, 80, 78, 71, 13, 10, 26, 10]), chunk('IHDR', ihdr)];
  if (p.plte) parts.push(chunk('PLTE', p.plte));
  if (p.trns) parts.push(chunk('tRNS', p.trns));
  parts.push(chunk('IDAT', z), chunk('IEND', new Uint8Array(0)));
  return Buffer.concat(parts);
}

function squeeze(buf: Buffer): Buffer {
  const { w, h, rgba } = decode(buf);
  // 1. screen every colour plan and filter plan with zlib, which ranks them the same way the final deflate does
  let pick: { p: Plan; data: Uint8Array; z: Uint8Array; m: number } | null = null;
  const plans = reductions(w, h, rgba);
  for (const p of plans) {
    const modes = p.ct === 3 ? [0, 5] : plans.length > 1 ? [0, 5] : [0, 2, 4, 5];
    for (const m of modes) {
      const data = filterImage(p, w, h, m);
      const z = deflateSync(data, { level: 4, memLevel: 9 });
      if (!pick || z.length < pick.z.length) pick = { p, data, z, m };
      gc();
    }
  }
  // the per-row brute-force filter pays off only where filtering helps at all
  if (pick!.m !== 0) {
    const data = filterImage(pick!.p, w, h, 6);
    const z = deflateSync(data, { level: 4, memLevel: 9 });
    if (z.length < pick!.z.length) pick = { p: pick!.p, data, z, m: 6 };
  }
  const { p, data } = pick!;
  pick = null;
  gc();
  // 2. re-deflate the winner with the optimal parser; keep it only if it inflates back exactly
  let z: Uint8Array = deflateSync(data, { level: 9, memLevel: 9 });
  const zo = zopfliLite(data, 4, 128, w * p.bpp + 1, p.bpp, 64);
  if (zo.length < z.length && Buffer.compare(inflateSync(zo), Buffer.from(data.buffer, data.byteOffset, data.length)) === 0) z = zo;
  return writePng(w, h, p, z);
}

for (const id of readdirSync(I).sort()) {
  const out = squeeze(readFileSync(join(I, id, 'image.png')));
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), out, { mode: 0o644 });
  gc();
}
