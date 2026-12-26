function buildOriginal196EarlyDigitRows(diagnostic) {
  if (diagnostic.schema !== "p196-original18-actual196-head4-bound-v1" ||
      JSON.stringify(diagnostic.range) !== "[0,96]" ||
      JSON.stringify(diagnostic.prefix) !== "[10,4,4,12]" ||
      diagnostic.full_values.length !== 97) throw Error("unexpected diagnostic scope");
  const rows = [];
  let n = 196n;
  for (let k = 0; k < 97; k++) {
    const decimal = n.toString();
    const digits = [...decimal].reverse().map(Number);
    const width = digits.length;
    const prefix = Array.from({length:Math.min(width,6)},
      (_,i)=>digits[i]+digits[width-1-i]);
    const expected = diagnostic.full_values[k];
    if (expected.k !== k || expected.width !== width ||
        JSON.stringify(expected.prefix) !== JSON.stringify(prefix))
      throw Error("diagnostic mismatch at " + k);
    if (width >= 4 && JSON.stringify(prefix.slice(0,4)) === "[10,4,4,12]")
      throw Error("forbidden early head at " + k);
    rows.push({k,decimal,width,digits,prefix});
    if (k < 96) n += BigInt([...decimal].reverse().join(""));
  }
  return {schema:"p196-original196-early-head4-full-digit-table-v1",
    status:"EXACT_JAVASCRIPT_DATA_NOT_LEAN_ACCEPTANCE",
    range:[0,96],step_count:96,source_seed:"196",rows,
    original_prefix_diagnostic:"3a9138d5686ca24f8d669be957ffcbb7c2bab342",
    exact_prefix_diagnostic_matches:97,
    kernel_certificate_status:"SOURCE_PENDING",
    fixed196_conjecture_resolved:false};
}
