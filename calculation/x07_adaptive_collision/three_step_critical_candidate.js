function checkThreeStepCriticalCandidate(D) {
  const reflected=h=>h.concat([...h].reverse());
  function step(q) {
    let c=0; const d=[];
    for (const a of q) { const z=a+c; d.push(z%10); c=Math.floor(z/10); }
    if(c) d.push(c);
    return d.map((a,i)=>a+d[d.length-1-i]);
  }
  function rank(a,p,f,t,b,v) {
    const G=D.global_dictionary;
    const code=G.rows[G.matrices[G.slices[G.outer_ids[a-1]][p]][f]][t];
    const index=Math.floor(code/128), base=code%128;
    const local=index===0?0:D.local_rows[D.local_matrices[D.member_matrix_ids[index-1]][b]][v];
    return {index,base,local,rank:base+local};
  }
  const half=[3,0,9,10,4,10,6,0,0,0,0,0,0,6,10,4,10].concat(Array(13).fill(0));
  const rows=[reflected(half)];
  for(let j=0;j<3;j++) rows.push(step(rows[rows.length-1]));
  const q=rows[2], t=rows[3];
  const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
  if(!eq(rows.map(x=>x.length),[60,60,60,61]) ||
     !eq([7,6,5,4].map(i=>q[i]),[1,6,2,0]) ||
     !eq([12,13,14,15].map(i=>q[i]),[1,6,2,0]) ||
     !eq([8,7,6,5].map(i=>t[i]),[1,7,8,2]) ||
     !eq([12,13,14,15].map(i=>t[i]),[1,7,8,2]) ||
     !eq(q.slice(0,2),[12,2]) || !eq(t.slice(0,2),[3,5]) ||
     q.slice(8,12).some(Boolean) || t.slice(9,12).some(Boolean))
    throw Error("literal physical candidate mismatch");
  const beforeRank=rank(12,1,6,2,2,0), afterRank=rank(3,1,7,8,5,2);
  if(beforeRank.rank!==0 || afterRank.rank!==121 ||
     beforeRank.index!==0 || afterRank.index!==0) throw Error("saved rank lookup mismatch");
  return {scope:"One exact literal candidate and two saved lookups only; no graph census or Lean acceptance",rows,beforeRank,afterRank};
}
