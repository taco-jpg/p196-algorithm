function decodeBase64Strict(content, expectedSize) {
  const need = (b, c) => { if (!b) throw Error(c); };
  need(typeof content === "string", "BASE64_STRING");
  need(Number.isSafeInteger(expectedSize) && expectedSize >= 0 && expectedSize <= 2097152, "BASE64_SIZE");
  need(content.length <= Math.ceil(expectedSize / 3) * 4 + Math.ceil(expectedSize / 30) + 128, "BASE64_ENCODED_BOUND");
  const s = content.replace(/\r?\n/g, "");
  need(s.length % 4 === 0, "BASE64_LENGTH");
  const pad = s.endsWith("==") ? 2 : s.endsWith("=") ? 1 : 0;
  need(s.length / 4 * 3 - pad === expectedSize, "BASE64_DECODED_SIZE");
  const tab = new Int16Array(128); tab.fill(-1);
  const alphabet = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  for (let i = 0; i < alphabet.length; i++) tab[alphabet.charCodeAt(i)] = i;
  const out = new Uint8Array(expectedSize);
  let p = 0;
  for (let i = 0; i < s.length; i += 4) {
    const last = i + 4 === s.length;
    const a = s.charCodeAt(i), b = s.charCodeAt(i + 1), c = s.charCodeAt(i + 2), d = s.charCodeAt(i + 3);
    need(a < 128 && b < 128 && tab[a] >= 0 && tab[b] >= 0, "BASE64_FIRST_PAIR");
    need(c < 128 && d < 128, "BASE64_ASCII");
    const vc = c === 61 ? 0 : tab[c], vd = d === 61 ? 0 : tab[d];
    need(vc >= 0 && vd >= 0, "BASE64_ALPHABET");
    need((c !== 61 && d !== 61) || last, "BASE64_EARLY_PADDING");
    need(c !== 61 || d === 61, "BASE64_PADDING_ORDER");
    if (last && pad === 2) need((tab[b] & 15) === 0, "BASE64_NONCANONICAL_TWO");
    if (last && pad === 1) need((vc & 3) === 0, "BASE64_NONCANONICAL_ONE");
    const value = (tab[a] << 18) | (tab[b] << 12) | (vc << 6) | vd;
    if (p < expectedSize) out[p++] = value >>> 16;
    if (p < expectedSize) out[p++] = value >>> 8;
    if (p < expectedSize) out[p++] = value;
  }
  need(p === expectedSize, "BASE64_FINAL_SIZE");
  return out;
}
