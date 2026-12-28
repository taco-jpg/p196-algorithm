/* Exact transport for the prospective symbol-8 parity refinement.
 * No candidate construction, physical relation, snapshot restoration or labeling.
 */
const BASE = 5990310891379200n;
const STATES = 2n * BASE;
const SLOTS = 11n * STATES;
const DECIMAL = /^(0|[1-9][0-9]*)$/;
function fail(message) { throw new TypeError(message); }
function byteLength(text) {
  let n = 0;
  for (const ch of text) {
    const c = ch.codePointAt(0);
    n += c < 0x80 ? 1 : c < 0x800 ? 2 : c < 0x10000 ? 3 : 4;
  }
  return n;
}
function intIn(value, limit, name) {
  if (typeof value !== "number" || !Number.isSafeInteger(value) ||
      Object.is(value, -0) || value < 0 || value >= limit) fail(name);
  return value;
}
function base(value) { return intIn(value, Number(BASE), "base range"); }
function bit(value) { return intIn(value, 2, "bit range"); }
function center(value) { return intIn(value, 11, "center slot range"); }
function decimal(text, limit) {
  if (typeof text !== "string" || text.length === 0 ||
      text.length > (limit - 1n).toString().length || !DECIMAL.test(text))
    fail("canonical decimal required");
  const value = BigInt(text);
  if (value >= limit) fail("decimal range");
  return value;
}
function baseDecimal(text) {
  const q = decimal(text, BASE), value = Number(q);
  if (!Number.isSafeInteger(value) || BigInt(value) !== q) fail("exact base conversion");
  return value;
}
function arrayKey(text, tag, arity, maximumBytes) {
  if (typeof text !== "string" || byteLength(text) > maximumBytes) fail("key byte bound");
  let a;
  try { a = JSON.parse(text); } catch { fail("JSON key required"); }
  if (!Array.isArray(a) || a.length !== arity || a[0] !== tag ||
      JSON.stringify(a) !== text) fail("canonical tagged key required");
  return a;
}
export function createSymbol8Transport(legacy = null) {
  // The supplied validator is receiver-independent; snapshot its frozen binding.
  if (legacy !== null && typeof legacy !== "object") fail("legacy contract object");
  legacy = legacy === null ? null : Object.freeze({
    maximumKeyUtf8Bytes: legacy.maximumKeyUtf8Bytes,
    isCanonicalKey: legacy.isCanonicalKey
  });
  if (legacy !== null &&
      (typeof legacy !== "object" ||
       typeof legacy.isCanonicalKey !== "function" ||
       !Number.isSafeInteger(legacy.maximumKeyUtf8Bytes) ||
       legacy.maximumKeyUtf8Bytes < 0 ||
       !Number.isSafeInteger(6 * legacy.maximumKeyUtf8Bytes + 128)))
    fail("frozen legacy codec contract required");
  function legacyKey(key) {
    if (legacy === null) fail("legacy product codec is not bound");
    if (typeof key !== "string" ||
        byteLength(key) > legacy.maximumKeyUtf8Bytes ||
        legacy.isCanonicalKey(key) !== true) fail("legacy product key");
    return key;
  }
  function stateKey(q, r) {
    return JSON.stringify(["s8p2q-v1", String(base(q)), bit(r)]);
  }
  function parseStateKey(text) {
    const a = arrayKey(text, "s8p2q-v1", 3, 128);
    return {baseNumber: baseDecimal(a[1]), bit: bit(a[2])};
  }
  function terminalKey(q, r, c) {
    return JSON.stringify(["s8p2s-v1", String(base(q)), bit(r), center(c)]);
  }
  function parseTerminalKey(text) {
    const a = arrayKey(text, "s8p2s-v1", 4, 128);
    return {baseNumber: baseDecimal(a[1]), bit: bit(a[2]), centerSlot: center(a[3])};
  }
  function productKey(oldKey, inputBit, outputBit) {
    return JSON.stringify(["s8p2p-v1", legacyKey(oldKey), bit(inputBit), bit(outputBit)]);
  }
  function parseProductKey(text) {
    if (legacy === null) fail("legacy product codec is not bound");
    const a = arrayKey(text, "s8p2p-v1", 4, 6 * legacy.maximumKeyUtf8Bytes + 128);
    return {legacyExactProductKey: legacyKey(a[1]), inputBit: bit(a[2]), outputBit: bit(a[3])};
  }
  function stateIndex(q, r) { return (2n * BigInt(base(q)) + BigInt(bit(r))).toString(); }
  function parseStateIndex(text) {
    const z = decimal(text, STATES);
    return {baseNumber: Number(z / 2n), bit: Number(z % 2n)};
  }
  function slotIndex(q, r, c) {
    return (11n * BigInt(stateIndex(q, r)) + BigInt(center(c))).toString();
  }
  function parseSlotIndex(text) {
    const z = decimal(text, SLOTS), s = z / 11n;
    return {baseNumber: Number(s / 2n), bit: Number(s % 2n), centerSlot: Number(z % 11n)};
  }
  function advancePairBit(r, symbol) {
    bit(r);
    intIn(symbol, 19, "pair label range");
    return symbol === 8 ? 1 - r : r;
  }
  function advanceOutputExtraBit(r, extraPair) {
    bit(r);
    return extraPair === null ? r : advancePairBit(r, extraPair);
  }
  return Object.freeze({
    capacities: Object.freeze({
      baseStateCountDecimal: BASE.toString(),
      stateCountDecimal: STATES.toString(),
      slotCountDecimal: SLOTS.toString()
    }),
    stateKey, parseStateKey, terminalKey, parseTerminalKey,
    productKey, parseProductKey, stateIndex, parseStateIndex, slotIndex, parseSlotIndex,
    advancePairBit, advanceOutputExtraBit, legacyCodecBound: legacy !== null
  });
}
