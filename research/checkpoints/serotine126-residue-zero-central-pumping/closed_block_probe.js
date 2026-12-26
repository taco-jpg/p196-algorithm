function closedBlock(state, input, clock) {
  let q=input.slice();
  const rows=[q], lowers=[], uppers=[];
  for(let t=0;t<clock.length;t++){
    if(q[q.length-1]!==state.previous[t]) return null;
    const lo=[state.lower[t]];
    for(const x of q) lo.push(Math.floor((x+lo[lo.length-1])/10));
    if(lo[lo.length-1]!==state.lower[t]) return null;
    const hi=Array(q.length+1);hi[q.length]=state.upper[t];
    for(let i=q.length-1;i>=0;i--)hi[i]=Math.floor((q[i]+hi[i+1])/10);
    if(hi[0]!==state.upper[t]) return null;
    const next=q.map((x,i)=>(x+lo[i])%10+(clock[t]===0?(x+hi[i+1])%10:((i===0?state.previous[t]:q[i-1])+hi[i])%10));
    lowers.push(lo);uppers.push(hi);rows.push(next);q=next;
  }
  if(q[q.length-1]!==state.previous[clock.length]||q.some(x=>x>9))return null;
  return{input,rows,lowers,uppers};
}
export { closedBlock };
