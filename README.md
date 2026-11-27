# makefun-png-squeeze

An entry for make.fun's [Squeeze screenshots into the smallest PNG, 27 November 2026](https://make.fun/bounty/png-squeeze-01-run-20261127) bounty.

`main.ts` reads each stored 1280×720 RGBA screenshot from `/input/<id>/image.png` and writes the smallest lossless PNG it finds to `/output/<id>/image.png`:

1. Colour-type reduction when it is lossless: palette (with a short tRNS) for at most 256 colours, grey or grey+alpha, RGB when every pixel is opaque. Bit depth stays 8.
2. Row filters: none, up, paeth, per-row minimum-sum, and a per-row brute force that keeps the filter whose row deflates smallest after the previous 32 KiB. Plans are screened with zlib.
3. The winner is re-deflated by `deflate.ts`, a small optimal-parsing deflate in the manner of zopfli: a hash-chain match finder plus the image's structural distances (previous pixel, rows above), an iterated shortest-path parse over a bit-cost model, and dynamic-Huffman blocks merged while that saves bits. The result is kept only if it inflates back byte for byte.

Only Node's built-in modules are used; the search is bounded by work counts, never the clock, so two runs write identical files.

Run locally on the kit's practice set:

```sh
mkdir -p out && MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Practice score with the kit's own scorer: 757,790 (house baseline fixed-paeth: 420,399).

MIT licensed.
