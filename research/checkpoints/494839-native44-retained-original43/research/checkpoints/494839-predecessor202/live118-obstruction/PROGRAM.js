function oneNeighbor54Through58(input) {
  const div = (a,b) => Math.floor(a/b);
  const getD = (a,i) => i < a.length ? a[i] : 0;
  const equal = (a,b) => a.length === b.length && a.every((x,i) => x === b[i]);
  const norm = (xs,c) => {
    const digits = [];
    for (const x of xs) { digits.push((x+c)%10); c = div(x+c,10); }
    return [digits,c];
  };
  const leftRow = t => input.left_rows[t%8];
  const clock = t => t%2 === 0 ? 1 : 0;
  const advance = t => t%4 === 0 ? 1 : 0;
  const cut = t => div(t+3,4);
  const leftLow = (t,j) => {
    const r = leftRow(t);
    const c = norm(r.concat(r),0)[1];
    return norm(r.slice(0,j%20),c)[1];
  };
  const leftHigh = (t,j) => {
    const r = leftRow(t), reverse = r.slice().reverse();
    const c = norm(reverse.concat(reverse),0)[1];
    return norm(r.slice(j%20).reverse(),c)[1];
  };
  const leftHighDigit = (t,j) => (getD(leftRow(t),j%20)+leftHigh(t,j+1))%10;
  const partialRaw = (t,src,inward) => {
    const low = norm(src,leftLow(t,cut(t)))[0];
    const high = norm(src.slice().reverse(),inward)[0].reverse();
    return src.map((_,i) => getD(low,i) +
      (clock(t) === 0 ? getD(high,i) :
        i === 0 ? leftHighDigit(t,cut(t)+19) : getD(high,i-1)));
  };

  const step=(s,q,c)=>partialRaw(s,q,c).slice(advance(s));
  const Q54=[5,10,5,14,9],Q55=[7,6,6,10,4],Q56=[14,12,13,0,9],Q58=[16,14,9,1];
  const records=[],matches=[];
  for(let x=0;x<19;x++)for(let c54=0;c54<2;c54++)for(let c55=0;c55<2;c55++){
    const q54=Q54.concat(x),q55=step(54,q54,c54),q56=step(55,q55,c55);
    const premise=equal(q55.slice(0,5),Q55)&&equal(q56.slice(0,5),Q56);
    const r={x,c54,c55,q54,q55,q56,premise,conclusion:equal(q56,Q56.concat(18))};
    records.push(r);if(premise)matches.push(r);
  }
  const at56=[0,1].map(c=>({c,output:step(56,Q56.concat(18),c)}));
  const at57=[0,1].map(c=>({c,output:step(57,[8,7,4,10,8],c),target_prefix:Q58}));
  return {schema:"p196-one-neighbor54-through58-evidence-v1",
    status:records.every(r=>!r.premise||r.conclusion)&&at56.every(r=>equal(r.output,[8,7,4,10,8]))&&at57.every(r=>!equal(r.output.slice(0,4),Q58))?"ALL80_FINITE_RECORDS_PASS":"FAILED",
    records,matches,at56,at57,scope:{two_step_cases:76,phase56_cases:2,phase57_cases:2,phase_start:54,phase_end:58,extra_coefficients:1},
    qualification:"New bounded local obstruction check only. No previous query replay. Lean proof and actual path composition remain pending."};
}
