function numericWindow() {
  const rows = [];
  let value = 7436n;
  for (let offset = 0; offset <= 30; offset++) {
    if (offset >= 12) {
      const j = offset - 12;
      const lower = value >= 10000000000n;
      const upper = value < 100000000000n;
      rows.push({j,clock196:offset+3,orbit7436_offset:offset,value:value.toString(),
        lower,upper,inside:lower&&upper,conclusion:j===4||j===5});
    }
    if (offset < 30) {
      let input = value, reversed = 0n;
      while (input > 0n) { reversed = 10n*reversed+input%10n; input=input/10n; }
      value += reversed;
    }
  }
  return rows;
}
