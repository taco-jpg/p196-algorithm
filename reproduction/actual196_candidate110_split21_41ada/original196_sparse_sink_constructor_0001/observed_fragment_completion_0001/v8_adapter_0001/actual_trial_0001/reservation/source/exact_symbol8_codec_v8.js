/* SOURCE-ONLY exact key-codec V8 bundle. No factory ran at publication. */
function makeExactSymbolEightV8Codec() {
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
function createSymbol8Transport(legacy = null) {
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

/* Exact legacy product-key binding for the current symbol-8 transport.
 * Retains the original checkedState, encode and decode bodies verbatim.
 * The frozen length below is the 46-state domain of the pinned physical data.
 * No transition table, constructor, labeling, frontier or search is evaluated.
 */

const LEGACY_BINDING = Object.freeze({
  schema: "p196.symbol8.exact_legacy_product_key_binding.v1",
  legacySourceGit: "38b3ac8b54396ebd66eed80a6cc57ddf52ae8b4c",
  legacySourceSha256: "45abed29b3c40b414e673d3e74712abc32f1ea861e1bdff214550de6ecba1624",
  physicalDataGit: "95689103424b6400e1a01219aaee900cfab26aed",
  physicalDataSha256: "de8865837b158a2eb06bc0c634e6a8c73c6f298460bda78f5ac2fac0889a50e0",
  physicalStateCount: 46,
  baseStateCountDecimal: "5990310891379200",
  maximumKeyUtf8Bytes: 36
});

function createLegacyProductKeyContract() {
  const N = 5990310891379200;
  const data = Object.freeze({states: Object.freeze({length: 46})});
  const checkedState = q => {
    if (!Number.isSafeInteger(q) || q < 0 || q >= N) throw Error("Invalid exact current state");
    return q;
  };
  const encode = (t, a, b) => {
    if (!Number.isSafeInteger(t) || t < 0 || t >= data.states.length) throw Error("Invalid physical-state component");
    return t + "," + checkedState(a) + "," + checkedState(b);
  };
  const decode = id => {
    const values = id.split(",").map(Number);
    if (values.length !== 3 || encode(...values) !== id) throw Error("Noncanonical product tuple");
    const [t,a,b] = values; return {t,a,b};
  };
  function isCanonicalKey(key) {
    if (typeof key !== "string" || key.length > LEGACY_BINDING.maximumKeyUtf8Bytes)
      return false;
    try { decode(key); return true; } catch { return false; }
  }
  return Object.freeze({
    maximumKeyUtf8Bytes: LEGACY_BINDING.maximumKeyUtf8Bytes,
    isCanonicalKey
  });
}

function createBoundSymbol8Transport() {
  return createSymbol8Transport(createLegacyProductKeyContract());
}

return Object.freeze({ createBoundSymbol8Transport,
 transport_source: Object.freeze({"bytes":4950,"sha256":"1ee3acd7f6359715e41782f43a64804fbc6c98dfc82aad148a7a2ba177d0ed6f","git_blob":"b02f523694f3ac9064f3f86903dcce4b28c13489"}),
 legacy_binding_source: Object.freeze({"bytes":2059,"sha256":"2bce347d6ecd4d9e547daf276bcffc9b5d26311d606ce137d058c4bd718023f0","git_blob":"53a1d6438bf64d4e9f9172b1fd66a2bc7fc4bd80"}) });
}
