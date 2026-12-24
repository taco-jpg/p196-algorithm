// One constructed decimal history. No seed enumeration or proof acceptance.
// Original control: bbf2b5fecc870a922eaf0a12e64f16d829fcf2d7.
const n0 = 99582717599n;
const factor = 10n ** 15n + 1n;
const reverse10 = n => BigInt(n.toString().split("").reverse().join(""));
const paired = n => {
  const digits = n.toString().split("").reverse().map(Number);
  return digits.map((x, i) => x + digits[digits.length - 1 - i]);
};
const rows = [];
let original = n0, doubled = n0 * factor;
for (let j = 0; j <= 6; j++) {
  const q = paired(doubled);
  let carry = 0;
  for (const x of q) carry = Math.floor((x + carry) / 10);
  rows.push({j, n: doubled.toString(), width: doubled.toString().length,
    pair0: q[0], pair1: q[1], carry,
    palindrome: doubled === reverse10(doubled),
    mod11: Number(doubled % 11n), mod9: Number(doubled % 9n),
    factor_identity: doubled === original * factor, original: original.toString()});
  original += reverse10(original);
  doubled += reverse10(doubled);
}
const result = {
  status: "COMPUTATIONAL_SINGLE_LITERAL_CHECK_ONLY_NOT_LEAN_VERIFIED",
  construction: "99582717599 * (10^15 + 1)", seed: rows[0].n,
  factor: factor.toString(), rows, checked_seeds: 1, enumeration: false,
  original_control_reused: "bbf2b5fecc870a922eaf0a12e64f16d829fcf2d7",
  p196: "UNDECIDED"
};
console.log(JSON.stringify(result, null, 2));

