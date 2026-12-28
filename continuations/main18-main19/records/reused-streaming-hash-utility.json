"use strict";
/*
 * Incremental file-integrity reader for Functions.
 * Evaluate this factory body with new Function(source)().
 * No Node, WebCrypto, whole-input byte array, or canonical verifier dependency.
 */
const MAX_PART_BYTES = 4 * 1024 * 1024;
const MAX_TOTAL_BYTES = Number.MAX_SAFE_INTEGER - 64;
const SCRATCH_BYTES = 16 * 1024;
const K256 = new Uint32Array([
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
]);
function textLength(text, limit) {
  if (typeof text !== "string") throw new TypeError("UTF-8 input must be a string");
  let bytes = 0;
  for (let i = 0; i < text.length; i++) {
    const c = text.charCodeAt(i);
    if (c < 0x80) bytes++;
    else if (c < 0x800) bytes += 2;
    else if (c >= 0xd800 && c <= 0xdbff) {
      const low = text.charCodeAt(i + 1);
      if (!(low >= 0xdc00 && low <= 0xdfff))
        throw new TypeError("Unpaired high surrogate; split UTF-8 text only at scalar boundaries");
      i++;
      bytes += 4;
    } else if (c >= 0xdc00 && c <= 0xdfff) {
      throw new TypeError("Unpaired low surrogate");
    } else bytes += 3;
    if (bytes > limit) throw new RangeError("UTF-8 byte bound exceeded");
  }
  return bytes;
}
function utf8ByteLength(text) {
  return textLength(text, MAX_TOTAL_BYTES);
}
function encodeScalars(text, buffer, consume) {
  let used = 0;
  for (let i = 0; i < text.length; i++) {
    let c = text.charCodeAt(i), width;
    if (c < 0x80) width = 1;
    else if (c < 0x800) width = 2;
    else if (c >= 0xd800 && c <= 0xdbff) {
      c = 0x10000 + ((c - 0xd800) << 10) + (text.charCodeAt(++i) - 0xdc00);
      width = 4;
    } else width = 3;
    if (used + width > buffer.length) {
      consume(buffer, used);
      used = 0;
    }
    if (width === 1) buffer[used++] = c;
    else if (width === 2) {
      buffer[used++] = 0xc0 | (c >>> 6);
      buffer[used++] = 0x80 | (c & 63);
    } else if (width === 3) {
      buffer[used++] = 0xe0 | (c >>> 12);
      buffer[used++] = 0x80 | ((c >>> 6) & 63);
      buffer[used++] = 0x80 | (c & 63);
    } else {
      buffer[used++] = 0xf0 | (c >>> 18);
      buffer[used++] = 0x80 | ((c >>> 12) & 63);
      buffer[used++] = 0x80 | ((c >>> 6) & 63);
      buffer[used++] = 0x80 | (c & 63);
    }
  }
  if (used) consume(buffer, used);
}
function encodeUtf8Part(text) {
  const n = textLength(text, MAX_PART_BYTES);
  const result = new Uint8Array(n);
  if (n) encodeScalars(text, result, function () {});
  return result;
}
function rotateRight(x, n) { return (x >>> n) | (x << (32 - n)); }
function rotateLeft(x, n) { return (x << n) | (x >>> (32 - n)); }
function hexWord(x) { return (x >>> 0).toString(16).padStart(8, "0"); }
function byteEngine(kind) {
  const sha256 = kind === "sha256";
  const state = new Uint32Array(sha256
    ? [0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19]
    : [0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0]);
  const words = new Uint32Array(sha256 ? 64 : 80);
  const block = new Uint8Array(64);
  let used = 0, bytes = 0, finished = false, result = null;
  function compress(input, offset) {
    for (let i = 0; i < 16; i++) {
      const j = offset + i * 4;
      words[i] = (input[j] << 24) | (input[j + 1] << 16) | (input[j + 2] << 8) | input[j + 3];
    }
    if (sha256) {
      for (let i = 16; i < 64; i++) {
        const x = words[i - 15], y = words[i - 2];
        words[i] = words[i - 16] + (rotateRight(x,7) ^ rotateRight(x,18) ^ (x >>> 3))
          + words[i - 7] + (rotateRight(y,17) ^ rotateRight(y,19) ^ (y >>> 10));
      }
      let a=state[0],b=state[1],c=state[2],d=state[3],e=state[4],f=state[5],g=state[6],h=state[7];
      for (let i = 0; i < 64; i++) {
        const t1 = (h + (rotateRight(e,6)^rotateRight(e,11)^rotateRight(e,25))
          + ((e&f)^(~e&g)) + K256[i] + words[i]) | 0;
        const t2 = ((rotateRight(a,2)^rotateRight(a,13)^rotateRight(a,22))
          + ((a&b)^(a&c)^(b&c))) | 0;
        h=g; g=f; f=e; e=(d+t1)|0; d=c; c=b; b=a; a=(t1+t2)|0;
      }
      state[0]+=a; state[1]+=b; state[2]+=c; state[3]+=d;
      state[4]+=e; state[5]+=f; state[6]+=g; state[7]+=h;
    } else {
      for (let i = 16; i < 80; i++)
        words[i] = rotateLeft(words[i-3]^words[i-8]^words[i-14]^words[i-16], 1);
      let a=state[0],b=state[1],c=state[2],d=state[3],e=state[4];
      for (let i = 0; i < 80; i++) {
        const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d);
        const k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6;
        const t=(rotateLeft(a,5)+f+e+k+words[i])|0;
        e=d; d=c; c=rotateLeft(b,30); b=a; a=t;
      }
      state[0]+=a; state[1]+=b; state[2]+=c; state[3]+=d; state[4]+=e;
    }
  }
  function write(input, length) {
    if (finished) throw new Error("Hash already finalized");
    if (bytes > Number.MAX_SAFE_INTEGER - length) throw new RangeError("Hash length is not exact");
    bytes += length;
    let offset = 0;
    while (offset < length) {
      if (used === 0 && length - offset >= 64) {
        compress(input, offset);
        offset += 64;
      } else {
        const take = Math.min(64 - used, length - offset);
        block.set(input.subarray(offset, offset + take), used);
        used += take;
        offset += take;
        if (used === 64) { compress(block, 0); used = 0; }
      }
    }
  }
  function digestHex() {
    if (finished) return result;
    let n = used;
    block[n++] = 0x80;
    if (n > 56) { block.fill(0, n); compress(block, 0); n = 0; }
    block.fill(0, n, 56);
    const high = Math.floor(bytes / 0x20000000);
    const low = (bytes % 0x20000000) * 8;
    for (let i = 0; i < 4; i++) {
      block[56+i] = (high >>> (24-i*8)) & 255;
      block[60+i] = (low >>> (24-i*8)) & 255;
    }
    compress(block, 0);
    result = "";
    for (let i = 0; i < state.length; i++) result += hexWord(state[i]);
    finished = true;
    return result;
  }
  return {write, digestHex};
}
function hasher(kind, expectedBytes) {
  const isBlob = kind === "blob";
  if (isBlob && (!Number.isSafeInteger(expectedBytes) || expectedBytes < 0 || expectedBytes > MAX_TOTAL_BYTES))
    throw new RangeError("Git blob requires an exact nonnegative declared byte length");
  const engines = isBlob ? [byteEngine("sha256"), byteEngine("sha1")] : [byteEngine(kind)];
  if (isBlob) {
    const header = encodeUtf8Part("blob " + expectedBytes + "\0");
    engines[1].write(header, header.length);
  }
  let bytes = 0, finalized = false, result = null, scratch = null;
  function admit(n) {
    if (finalized) throw new Error("Hasher already finalized");
    if (n > MAX_PART_BYTES) throw new RangeError("One input part exceeds 4 MiB");
    if (bytes > MAX_TOTAL_BYTES - n) throw new RangeError("Total byte count is not exact");
    if (isBlob && bytes > expectedBytes - n) throw new RangeError("Git blob input exceeds declared length");
  }
  function consume(input, n) {
    for (let i = 0; i < engines.length; i++) engines[i].write(input, n);
  }
  function updateBytes(input) {
    if (!(input instanceof Uint8Array)) throw new TypeError("Byte input must be Uint8Array");
    admit(input.length);
    consume(input, input.length);
    bytes += input.length;
    return api;
  }
  function updateUtf8(text) {
    if (finalized) throw new Error("Hasher already finalized");
    const n = textLength(text, MAX_PART_BYTES);
    admit(n);
    if (n) {
      if (scratch === null) scratch = new Uint8Array(SCRATCH_BYTES);
      encodeScalars(text, scratch, consume);
    }
    bytes += n;
    return api;
  }
  function digest() {
    if (!finalized) {
      if (isBlob && bytes !== expectedBytes) throw new RangeError("Git blob input is incomplete");
      result = isBlob ? {bytes,sha256:engines[0].digestHex(),git_blob:engines[1].digestHex()}
        : engines[0].digestHex();
      finalized = true;
    }
    return isBlob ? {bytes:result.bytes,sha256:result.sha256,git_blob:result.git_blob} : result;
  }
  const api = Object.freeze({updateBytes,updateUtf8,updateText:updateUtf8,digest,byteLength:()=>bytes});
  return api;
}
return Object.freeze({
  MAX_PART_BYTES,MAX_TOTAL_BYTES,SCRATCH_BYTES,utf8ByteLength,encodeUtf8Part,
  createSHA256:()=>hasher("sha256",null),
  createSHA1:()=>hasher("sha1",null),
  createBlobHasher:expectedBytes=>hasher("blob",expectedBytes)
});
