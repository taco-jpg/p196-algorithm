function deriveLateWidthTenResidues(original) {
  return original.compatibility.results.flatMap((row, profile_index) => {
    if (row.W !== 10) return [];
    const F = row.F;
    if (F.length !== 9 || F[4] % 2 !== 0 ||
        F.some((x,i)=>x!==F[8-i] || x<0 || x>18))
      throw Error("original nine-column physical word mismatch");
    const alternating_sum = F.reduce((s,x,i)=>s+(i%2 ? -x : x),0);
    if (alternating_sum % 2) throw Error("nonintegral paired residue");
    const F_mod11 = ((alternating_sum/2)%11+11)%11;
    const successor = F.reduce((s,x,i)=>s+BigInt(x)*10n**BigInt(i),0n);
    const successor_mod11 = Number(successor%11n);
    if (successor_mod11 !== (2*F_mod11)%11)
      throw Error("odd-width residue bridge mismatch");
    return [{profile_index,bits:row.bits,clock:row.clock,F,
      alternating_sum,F_mod11,successor_value:successor.toString(),
      successor_mod11,frontier:row.original99017_frontier,
      positive_F_predecessor:row.positive_F_predecessors.length>0}];
  });
}
