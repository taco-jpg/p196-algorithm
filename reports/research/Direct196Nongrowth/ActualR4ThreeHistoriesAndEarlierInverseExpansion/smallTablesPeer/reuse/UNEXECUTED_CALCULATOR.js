return function(input) {
  const carry=(a,x)=>Math.floor((a+x)/10), digit=(a,x)=>(a+x)%10;
  let noOverflowCalls=0, overflowTailCalls=0;
  function noOverflowPred(p,x,y) {
    noOverflowCalls++;
    if(p.length===0) return [[]];
    const out=[];
    for(let a=0;a<19;a++) for(let z=0;z<2;z++)
      if(carry(a,z)===y && p[0]===digit(a,x)+digit(a,z))
        for(const s of noOverflowPred(p.slice(1),carry(a,x),z)) out.push([a,...s]);
    return out;
  }
  function overflowTailPred(p,prev,x,y) {
    overflowTailCalls++;
    if(p.length===0) return [0,1].some(z=>carry(prev,z)===y)?[[]]:[];
    const out=[];
    for(let a=0;a<19;a++) for(let z=0;z<2;z++)
      if(carry(prev,z)===y && p[0]===digit(a,x)+digit(prev,z))
        for(const s of overflowTailPred(p.slice(1),a,carry(a,x),z)) out.push([a,...s]);
    return out;
  }
  function overflowPred(p) {
    if(p.length===0 || p[0]===0 || p[0]>10) return [];
    const a=p[0]<=9?p[0]+9:9;
    return overflowTailPred(p.slice(1),a,carry(a,0),1).map(s=>[a,...s]);
  }
  const rows=input.targets.map(({r,word})=>{
    const ng=noOverflowPred(word,0,0).filter(s=>(s[0]??0)>0),g=overflowPred(word);
    return {r,target:word,nonOverflow:ng,overflow:g,predecessors:[...ng,...g]};
  });
  return {schema:"root370-new-boundary-predecessor-result-v1",status:"COMPUTED_LEAN_TABLE_PENDING",
    rows,counts:{targets:rows.length,parentEntries:rows.reduce((n,r)=>n+r.predecessors.length,0),
    nonOverflowEntries:rows.reduce((n,r)=>n+r.nonOverflow.length,0),
    overflowEntries:rows.reduce((n,r)=>n+r.overflow.length,0),noOverflowCalls,overflowTailCalls},
    executions:1,oldTargetsExecuted:0,nativeInvocations:0};
};
