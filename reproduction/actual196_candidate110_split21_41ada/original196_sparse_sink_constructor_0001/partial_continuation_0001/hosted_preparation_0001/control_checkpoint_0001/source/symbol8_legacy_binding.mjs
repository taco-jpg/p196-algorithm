/* Exact legacy product-key binding for the current symbol-8 transport.
 * Retains the original checkedState, encode and decode bodies verbatim.
 * The frozen length below is the 46-state domain of the pinned physical data.
 * No transition table, constructor, labeling, frontier or search is evaluated.
 */
import { createSymbol8Transport } from "./symbol8_transport.mjs";

export const LEGACY_BINDING = Object.freeze({
  schema: "p196.symbol8.exact_legacy_product_key_binding.v1",
  legacySourceGit: "38b3ac8b54396ebd66eed80a6cc57ddf52ae8b4c",
  legacySourceSha256: "45abed29b3c40b414e673d3e74712abc32f1ea861e1bdff214550de6ecba1624",
  physicalDataGit: "95689103424b6400e1a01219aaee900cfab26aed",
  physicalDataSha256: "de8865837b158a2eb06bc0c634e6a8c73c6f298460bda78f5ac2fac0889a50e0",
  physicalStateCount: 46,
  baseStateCountDecimal: "5990310891379200",
  maximumKeyUtf8Bytes: 36
});

export function createLegacyProductKeyContract() {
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

export function createBoundSymbol8Transport() {
  return createSymbol8Transport(createLegacyProductKeyContract());
}
