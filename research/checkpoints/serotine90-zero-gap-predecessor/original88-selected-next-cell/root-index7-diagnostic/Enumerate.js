function extendOriginal18SeventhCells(seeds){
 const names=["V","Q","P","D","A","R","S","T"],out=[];
 const grown=new Set([0,4]);
 for(let seedIndex=0;seedIndex<seeds.length;seedIndex++){
  const seed=seeds[seedIndex],old=names.map(n=>seed[n]),low=[1,0,1,1,1,0,0,Math.floor(seed.T/10)],high=[seed.vh7,seed.qh7,seed.ph7,seed.dh7,seed.ah7,seed.rh7,seed.sh7,seed.th7];
  const walk=(r,value,values,nextLow,nextHigh)=>{
   if(value<0||value>18)return;
   for(let bit=0;bit<=1;bit++){
    if(Math.floor((value+bit)/10)!==high[r])continue;
    const l=Math.floor((value+low[r])/10);
    const vs=[...values,value],ls=[...nextLow,l],hs=[...nextHigh,bit];
    const next=grown.has(r)?((value+low[r])%10)+((old[r]+high[r])%10):2*value+low[r]+bit-10*(l+high[r]);
    if(next<0||next>18)continue;
    if(r===7)out.push({seed_index:seedIndex,values:vs,low_in:low,high_in:high,low_out:ls,high_out:hs,x13:next});
    else walk(r+1,next,vs,ls,hs);
   }
  };
  for(let v=0;v<=18;v++)walk(0,v,[],[],[]);
 }
 const branch14=out.filter(z=>seeds[z.seed_index].D===14),branch15=out.filter(z=>seeds[z.seed_index].D===15);
 const forced14=branch14.every(z=>{
  const s=seeds[z.seed_index],[V,Q,P,D,A,R]=z.values;
  return V===9&&Q===9&&P===18&&D===17+z.high_out[2]&&s.dh7===1&&s.A===10&&s.ah7===1&&s.R===3&&A>=15&&A<=18&&R===A-8;
 });
 if(!forced14)throw Error("conditional14 diagnostic disagreement");
 return{schema:"p196-original18-index7-necessary-physical-cells-v1",status:"COMPUTATIONAL_NOT_LEAN",rows:names,source_index:6,target_index:7,seeds,transitions:out,seed_count:seeds.length,transition_count:out.length,live_seed_count:new Set(out.map(x=>x.seed_index)).size,branch14_count:branch14.length,branch15_count:branch15.length,branch14_forced_assertion:forced14,lean_executed:false,global_realizability:false};
}
