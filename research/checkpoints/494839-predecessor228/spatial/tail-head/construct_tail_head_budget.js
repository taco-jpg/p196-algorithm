function constructTailHeadBudget(input) {
 const start=Date.now(),w=23,ps=Array.from({length:w},(_,i)=>i),attempts=[],rows=input.rows;
 if(input.width!==23||rows.length!==240||input.moment_offsets.length!==9)throw Error("FIXED_SCOPE");
 const mod=(x,m)=>((x%m)+m)%m;
 const sm=a=>a.reduce((s,x)=>s+x,0),jm=a=>a.reduce((s,x,i)=>s+i*x,0);
 let tested=0;
 function bounds(total,cap,positions) {
  if(total<0||total>cap*positions.length)return null;
  const fill=p=>{let left=total,sum=0;for(const i of p){const x=Math.min(cap,left);sum+=i*x;left-=x;}return sum;};
  return [fill(positions),fill([...positions].reverse())];
 }
 function frame(total,cap,fixed) {
  const f=Object.entries(fixed).map(([i,x])=>[Number(i),x]);
  if(f.some(([i,x])=>i<0||i>=w||x<0||x>cap))return null;
  const free=ps.filter(i=>!(String(i) in fixed)),left=total-sm(f.map(x=>x[1])),fm=f.reduce((s,[i,x])=>s+i*x,0),b=bounds(left,cap,free);
  return b?{total,cap,fixed,free,left,fm,min:fm+b[0],max:fm+b[1]}:null;
 }
 function buildPositions(positions,cap,total,target) {
  const v=Array(w).fill(0);let rem=total;
  for(const i of positions){v[i]=Math.min(cap,rem);rem-=v[i];}
  let extra=target-jm(v);if(rem||extra<0)throw Error("CONSTRUCT_INITIAL");
  const step=positions.length>1?positions[1]-positions[0]:1;
  if(extra%step)throw Error("CONSTRUCT_PARITY");
  while(extra>0){
   let moved=false;
   for(let j=positions.length-2;j>=0;j--){
    const i=positions[j],k=positions[j+1],delta=k-i;
    const z=Math.min(v[i],cap-v[k],Math.floor(extra/delta));
    if(z){v[i]-=z;v[k]+=z;extra-=z*delta;moved=true;break;}
   }
   if(!moved)throw Error("CONSTRUCT_STUCK");
  }
  if(sm(v)!==total||jm(v)!==target)throw Error("CONSTRUCT_IDENTITY");
  return v;
 }
 function buildFrame(f,target) {
  const v=buildPositions(f.free,f.cap,f.left,target-f.fm);
  for(const [i,x] of Object.entries(f.fixed))v[Number(i)]=x;
  if(sm(v)!==f.total||jm(v)!==target)throw Error("FRAME_IDENTITY");
  return v;
 }
 function headDomain(t) {
  const k=t%80;
  if(k===25)return[6,8];if(k===26)return[12,17];if(k===27)return[9,14];if(k===45)return[4,9];
  return[input.left_rows[t%8][Math.floor((t+3)/4)%20]];
 }
 for(const offset of input.moment_offsets){
  const budgets=[],failed=[];
  for(let t=0;t<240;t++){
   if(Date.now()-start>input.limits.wall_ms)return{schema:"p196-tail-head-spatial-budget-result-v1",status:"WALL_LIMIT_UNADOPTED",attempts,offset,partial:budgets,failed,tested};
   const r=rows[t],rn=rows[(t+1)%240],J=r.base_moment+offset,Jn=rn.base_moment+offset;
   const c=r.scalar_carry,l=r.low_inlet,h=r.high_exit,d=r.scalar_digit,g=r.clock,a=r.advance,scalar=input.scalar_stock[t%6];
   let found=null;
   for(const head of headDomain(t)){
    const efree=ps.filter(i=>i%2===0&&i!==0&&i!==22),ofree=ps.filter(i=>i%2===1);
    const er=r.even_mass-head-scalar,eb=bounds(er,18,efree),ob=bounds(r.odd_mass,18,ofree);
    if(!eb||!ob)continue;
    const freeJ=J-22*scalar;let JE=Math.max(eb[0],freeJ-ob[1]);JE+=mod(eb[0]-JE,2);const JO=freeJ-JE;
    if(JE>eb[1]||JO<ob[0]||JO>ob[1]||mod(JO-ob[0],2))continue;
    const preValues=t%2===1?[c]:[0,1];
    for(const pre of preValues){for(const inward of [0,1]){
     if(Math.floor((head+inward)/10)!==h||Math.floor((scalar+pre)/10)!==c)continue;
     const lf={0:Math.floor((head+l)/10),21:pre,22:c},hf={0:h,1:inward,22:c};
     for(let KL=0;KL<=23;KL++){
      const KH=r.carry-KL,lc=frame(KL,1,lf),hc=frame(KH,1,hf);if(!lc||!hc)continue;
      const U=r.mass+l-c-9*KL,V=r.mass+c-h-9*KH;
      const uf=frame(U,9,{0:(head+l)%10,22:(scalar+pre)%10}),vf=frame(V,9,{0:(head+inward)%10,22:d});
      if(!uf||!vf)continue;
      const numerator=2*J+KL+(1-g)*h+2*a*w*d+g*r.mass-Jn-a*r.next_mass-(1-g)*c-(1+9*g)*KH-g*w*d;
      if(numerator<0||numerator%9)continue;
      const M=numerator/9;
      for(let ML=lc.min;ML<=lc.max;ML++){
       tested++;
       const MH=M-ML;if(MH<hc.min||MH>hc.max)continue;
       const JU=J-9*ML+KL-w*c,JV=J-9*MH-KH+h+22*c;
       if(JU<uf.min||JU>uf.max||JV<vf.min||JV>vf.max)continue;
       const low=buildFrame(lc,ML),high=buildFrame(hc,MH),ud=buildFrame(uf,JU),vd=buildFrame(vf,JV);
       const qe=buildPositions(efree,18,er,JE),qo=buildPositions(ofree,18,r.odd_mass,JO);
       const q=qe.map((x,i)=>x+qo[i]);q[0]=head;q[22]=scalar;
       if(sm(q)!==r.mass||jm(q)!==J||sm(low)+sm(high)!==r.carry)throw Error("WHOLE_LEDGER");
       found={phase:t,head,tail:scalar,low_pretail:pre,head_inward:inward,J,Jn,low_count:KL,high_count:KH,low_moment:ML,high_moment:MH,low_sum:U,high_sum:V,low_digit_moment:JU,high_digit_moment:JV,coefficient_budget:q,low_carry_positions:low,high_carry_positions:high,low_digit_budget:ud,high_digit_budget:vd,low_count_moment_bounds:[lc.min,lc.max],high_count_moment_bounds:[hc.min,hc.max],normalized_moment_bounds:{low:[uf.min,uf.max],high:[vf.min,vf.max]},source_parity_moments:{even:JE+22*scalar,odd:JO}};
       break;
      }
      if(found)break;
     }
     if(found)break;
    }if(found)break;}
    if(found)break;
   }
   if(found)budgets.push(found);else failed.push(t);
  }
  attempts.push({offset,completed:budgets.length,failed,budgets});
  if(failed.length===0){
   const result={schema:"p196-tail-head-spatial-budget-result-v1",status:"COMPLETE_FEASIBLE_RELAXATION",width:23,offset,phase_count:240,budgets,attempts,tested,full_normalization_evaluations:0,endpoint_quotients:"NEW_BOUNDED_ARITHMETIC_ONLY",temporal_edge_evaluations:0,native_invocations:0,limitation:input.limitation};
   const raw=JSON.stringify(result)+"\n";
   if(raw.length>input.limits.max_bytes)return{...result,status:"OUTPUT_LIMIT_UNADOPTED"};
   if(Date.now()-start>input.limits.wall_ms)return{...result,status:"FINALIZATION_WALL_LIMIT_UNADOPTED"};
   return result;
  }
 }
 return{schema:"p196-tail-head-spatial-budget-result-v1",status:"FIXED_OFFSET_ANSATZ_EXHAUSTED_NOT_GLOBAL_INFEASIBILITY",attempts,tested,full_normalization_evaluations:0,endpoint_quotients:"NEW_BOUNDED_ARITHMETIC_ONLY",temporal_edge_evaluations:0,limitation:input.limitation};
}
