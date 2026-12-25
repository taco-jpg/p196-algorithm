function gitBlobSha1(bytes) {
  const prefix = new Uint8Array(Array.from("blob " + bytes.length + "\0", c => c.charCodeAt(0)));
  const len = prefix.length + bytes.length, size = Math.ceil((len + 9) / 64) * 64;
  const data = new Uint8Array(size); data.set(prefix); data.set(bytes, prefix.length); data[len] = 128;
  const view = new DataView(data.buffer); view.setUint32(size - 8, Math.floor(len / 0x20000000), false); view.setUint32(size - 4, (len * 8) >>> 0, false);
  const rol = (x, n) => (x << n) | (x >>> (32 - n));
  let h0 = 0x67452301, h1 = 0xefcdab89, h2 = 0x98badcfe, h3 = 0x10325476, h4 = 0xc3d2e1f0;
  const w = new Uint32Array(80);
  for (let off = 0; off < size; off += 64) {
    for (let i = 0; i < 16; i++) w[i] = view.getUint32(off + i * 4, false);
    for (let i = 16; i < 80; i++) w[i] = rol(w[i-3] ^ w[i-8] ^ w[i-14] ^ w[i-16], 1);
    let a = h0, b = h1, c = h2, d = h3, e = h4;
    for (let i = 0; i < 80; i++) {
      let f, k;
      if (i < 20) { f = (b & c) | (~b & d); k = 0x5a827999; }
      else if (i < 40) { f = b ^ c ^ d; k = 0x6ed9eba1; }
      else if (i < 60) { f = (b & c) | (b & d) | (c & d); k = 0x8f1bbcdc; }
      else { f = b ^ c ^ d; k = 0xca62c1d6; }
      const t = (rol(a, 5) + f + e + k + w[i]) >>> 0; e = d; d = c; c = rol(b, 30); b = a; a = t;
    }
    h0 = (h0 + a) >>> 0; h1 = (h1 + b) >>> 0; h2 = (h2 + c) >>> 0; h3 = (h3 + d) >>> 0; h4 = (h4 + e) >>> 0;
  }
  return [h0,h1,h2,h3,h4].map(x => x.toString(16).padStart(8,"0")).join("");
}
