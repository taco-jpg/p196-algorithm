/* SOURCE_ONLY. Fixed literal arithmetic checks for the supplied symbolic proof.
   This is not a parameter census or a replacement for Lean verification.
   Each update is exactly the original scan rule: digit=(x+c)%10,
   nextCarry=floor((x+c)/10). No candidate inputs are enumerated. */
function checkFixedGrowingBlocks() {
  const supplied = [
    ["nine_zero", [9], 0, [9], 0],
    ["nine_one", [9], 1, [0], 1],
    ["U_prefix", [10,7,9,9,14,9], 0, [0,8,9,9,4,0], 1],
    ["U_suffix", [2,10,5,10], 1, [3,0,6,0], 1],
    ["U_suffix_reverse", [10,5,10,2], 1, [1,6,0,3], 0],
    ["U_prefix_reverse", [9,14,9,9,7,10], 0, [9,4,0,0,8,0], 1],
    ["alternating_pair", [6,3], 0, [6,3], 0],
    ["alternating_pair_reverse", [3,6], 0, [3,6], 0],
    ["V_prefix", [9,17,1,8,6,3], 0, [9,7,2,8,6,3], 0],
    ["V_suffix", [6,12,9,0,5], 0, [6,2,0,1,5], 0],
    ["V_centre", [14], 0, [4], 1],
    ["V_suffix_reverse", [5,0,9,12,6], 1, [6,0,9,2,7], 0],
    ["V_prefix_reverse", [3,6,8,1,17,9], 0, [3,6,8,1,7,0], 1]
  ];
  const records = supplied.map(([name, input, initialCarry, expectedDigits, expectedCarry]) => {
    let carry = initialCarry;
    const steps = input.map((x, i) => {
      const before = carry;
      const digit = (x + before) % 10;
      carry = Math.floor((x + before) / 10);
      return {i, coefficient:x, before, digit, after:carry,
        expected_digit:expectedDigits[i], passed:digit === expectedDigits[i]};
    });
    return {name,input,initialCarry,expectedDigits,expectedCarry,steps,
      finalCarry:carry,passed:carry === expectedCarry && steps.every(x => x.passed)};
  });
  return {schema:"p196.supplied-growing-scan-blocks.v1",
    status:"FIXED_LITERAL_CHECKS_ONLY_NO_KERNEL_EXECUTION",
    records,blocks:records.length,point_updates:records.reduce((n,r) => n+r.steps.length,0),
    failures:records.filter(r => !r.passed).length,
    parameter_values_tested:[],input_search:false,graph_search:false};
}
