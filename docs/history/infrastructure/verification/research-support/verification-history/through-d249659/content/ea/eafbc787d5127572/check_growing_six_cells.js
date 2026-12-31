function originalGrowingPrefix(output){
  let states=[{source:[10],low:[0,1],far:[1]}];
  for(let i=1;i<output.length;i++){
    const next=[];
    for(const s of states)for(let x=0;x<=18;x++)for(let z=0;z<2;z++){
      const previous=s.source.at(-1),lo=s.low.at(-1),hi=s.far.at(-1);
      if(Math.floor((previous+z)/10)!==hi)continue;
      if((x+lo)%10+(previous+z)%10!==output[i])continue;
      next.push({source:[...s.source,x],low:[...s.low,Math.floor((x+lo)/10)],far:[...s.far,z]});
    }
    states=next;
  }
  const closed=[];
  for(const s of states)for(let terminal=0;terminal<2;terminal++)if(Math.floor((s.source.at(-1)+terminal)/10)===s.far.at(-1))closed.push({...s,terminal,far:[...s.far,terminal]});
  return closed;
}
const rows=[];for(let v=0;v<=18;v++)for(const r of originalGrowingPrefix([1,7,7,8,9,v]))rows.push({v,...r});
return rows;
