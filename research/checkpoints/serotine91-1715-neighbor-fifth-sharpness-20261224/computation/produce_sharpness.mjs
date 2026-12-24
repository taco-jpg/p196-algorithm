// Exactly the three authored length-11 sharpness words; no search.
const selected = [10, 11, 14];
function digits(n) { return [...n.toString()].reverse().map(Number); }
function paired(ds) { return ds.map((d, i) => d + ds[ds.length - 1 - i]); }
function reverse(n) { return BigInt([...n.toString()].reverse().join("")); }
function assert(ok, message) { if (!ok) throw new Error(message); }
function produce() {
  return selected.map(k => {
    const sourceDigits = [9,6,9,k-9,9,9,0,0,0,0,1];
    const n = sourceDigits.reduce((sum,d,i) => sum + BigInt(d) * 10n ** BigInt(i), 0n);
    const m = n + reverse(n);
    const actualSourceDigits = digits(n);
    const targetDigits = digits(m);
    const sourcePairs = paired(actualSourceDigits), targetPairs = paired(targetDigits);
    const expectedSource = [10,6,9,k-9,9,18,9,k-9,9,6,10];
    const expectedTarget = [1,7,15,k,k+1,8,8,k+1,k,15,7,1];
    const carries = [0];
    const output = sourcePairs.map((q,i) => {
      const total = q + carries[i];
      carries.push(Math.floor(total / 10));
      return total % 10;
    });
    const extended = [...output, carries[carries.length - 1]];
    assert(JSON.stringify(actualSourceDigits) === JSON.stringify(sourceDigits), "source digits");
    assert(JSON.stringify(sourcePairs) === JSON.stringify(expectedSource), "source word");
    assert(JSON.stringify(targetPairs) === JSON.stringify(expectedTarget), "target word");
    assert(JSON.stringify(extended) === JSON.stringify(targetDigits), "actual carry normalization");
    assert(actualSourceDigits.length === 11 && targetDigits.length === 12, "widths");
    assert(targetPairs[4] === k + 1, "upper bound equality");
    return {k,source:n.toString(),reversed_source:reverse(n).toString(),successor:m.toString(),
      source_width:11,target_width:12,source_digits_little_endian:actualSourceDigits,
      source_paired_columns:sourcePairs,source_carries:carries,
      successor_digits_little_endian:targetDigits,successor_paired_columns:targetPairs,
      incoming_prefix:[1,7,15,k],fifth:k+1,status:"COMPUTATIONAL_ONLY_UNTIL_LEAN_ACCEPTANCE"};
  });
}
const result = produce();
process.stdout.write(JSON.stringify({schema:"p196-neighbor-fifth-sharpness-three-literals-v1",
  selected_count:3,search_performed:false,records:result}, null, 2) + "\n");
