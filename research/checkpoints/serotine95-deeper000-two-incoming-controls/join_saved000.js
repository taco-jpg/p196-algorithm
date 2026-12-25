function addTwoIncoming000(originalHistories, prefixStep) {
  const original000 = originalHistories.filter(h => h.case === "000");
  const cases = [{name:"53_NG",head:[5,3],clock:0,outputSecond:7},{name:"917_G",head:[9,17],clock:1,outputSecond:7},{name:"58_NG",head:[5,8],clock:0,outputSecond:16}];
  const joined = [];
  for (const c of cases) for (let a2=0;a2<=18;a2++) for (let b0=0;b0<=1;b0++) {
    const a=[...c.head,a2], first=prefixStep(a,c.clock,b0);
    if (!first || first.next[0]!==10 || first.next[1]!==c.outputSecond) continue;
    for (let b1=0;b1<=1;b1++) {
      const second=prefixStep(first.next,1,b1);
      if (!second || second.next[0]!==1 || second.next[1]!==8) continue;
      for (let index=0;index<original000.length;index++) {
        const old=original000[index];
        if (second.next.some((v,j)=>v!==old.rows[0][j])) continue;
        joined.push({case:c.name,original000Index:index,rows:[a,first.next,...old.rows],stages:[{clock:c.clock,beta:b0,hi:first.hi,low:first.low},{clock:1,beta:b1,hi:second.hi,low:second.low},...old.stages]});
      }
    }
  }
  const unique = xs => [...new Set(xs)].sort((a,b)=>a-b);
  return {status:"COMPUTATIONAL_NECESSARY_PREFIX_RELAXATION_ONLY",input_count:original000.length,joined,summary:cases.map(c=>{const rows=joined.filter(x=>x.case===c.name);return {case:c.name,count:rows.length,old_histories:unique(rows.map(x=>x.original000Index)),initialThird:unique(rows.map(x=>x.rows[0][2])),tenThird:unique(rows.map(x=>x.rows[1][2])),oneEightThird:unique(rows.map(x=>x.rows[2][2])),oneOneSevenThird:unique(rows.map(x=>x.rows[5][2]))};}),old_histories_surviving:unique(joined.map(x=>x.original000Index))};
}
