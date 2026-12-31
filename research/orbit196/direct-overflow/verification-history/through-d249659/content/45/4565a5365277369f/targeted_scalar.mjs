function finiteTransitions() {
 const div=x=>Math.floor(x/10),mod=x=>x%10,bits=[0,1];
 function ng(head) {
  let states=[{source:[],low:[],far:[],lo:0,hi:0}];
  for(const y of head){
   const next=[];
   for(const st of states)for(let x=0;x<=18;x++)for(const far of bits){
    const low=div(x+st.lo);
    if(div(x+far)===st.hi&&mod(x+st.lo)+mod(x+far)===y)
     next.push({source:[...st.source,x],low:[...st.low,low],far:[...st.far,far],lo:low,hi:far});
   }
   states=next;
  }
  return states.map(({source,low,far})=>({source,low,far}));
 }
 function growing(head) {
  let states=[];
  for(let x=1;x<=18;x++)for(const far of bits){
   const low=div(x);
   if(1+mod(x)===head[0]&&div(x+far)===1)
    states.push({source:[x],low:[low],far:[far],lo:low,hi:far,prev:x});
  }
  for(const y of head.slice(1)){
   const next=[];
   for(const st of states)for(let x=0;x<=18;x++)for(const far of bits){
    const low=div(x+st.lo);
    if(div(x+far)===st.hi&&mod(x+st.lo)+mod(st.prev+st.hi)===y)
      next.push({source:[...st.source,x],low:[...st.low,low],far:[...st.far,far],lo:low,hi:far,prev:x});
   }
   states=next;
  }
  return states.map(({source,low,far})=>({source,low,far}));
 }
 return {ng,growing};
}

export function runDiagnostic() {
 const {ng,growing}=finiteTransitions();
 const cases={nongrowing4915516:ng([4,9,15,5,16]),growing4915516:growing([4,9,15,5,16]),nongrowing2417127:ng([2,4,17,12,7]),growing128163:growing([1,2,8,16,3])};
 const candidates=[],counterexamples=[];
 for(let p=0;p<2;p++)for(let z=0;z<2;z++)for(let r=0;r<2;r++)for(let a=0;a<19;a++){
  if(Math.floor((a+r)/10)!==z || (a+p)%10+(7+9*p+z)%10!==16)continue;
  const row={p,z,r,a,reverse_digit:(a+r)%10};candidates.push(row);
  if(row.reverse_digit<=3)counterexamples.push(row);
 }
 const growingFour=growing([4,9,15,5]),nextEmissions=[];
 for(const row of growingFour){
  const previous=row.source[3],lo=row.low[3],hi=row.far[3];
  for(let d=0;d<19;d++)for(let final=0;final<2;final++){
   if(Math.floor((d+final)/10)!==hi)continue;
   nextEmissions.push((d+lo)%10+(previous+hi)%10);
  }
 }
 return {
  schema:"p196.four_nine_fifteen_five_sixteen.targeted_scalar.v1",status:"FINITE_NEW_SCALAR_EVIDENCE_ONLY",cases,
  growing12816_penultimate_candidates:candidates,growing128163_scalar_counterexamples:counterexamples,
  growing49155_prefix:growingFour,growing49155_possible_fifth:[...new Set(nextEmissions)].sort((a,b)=>a-b),
  tested_last_scalar_inputs:152,
  qualification:"Targeted original carry and digit equations only. No orbit occurrence inference, graph recomputation, accepted-proof replay, or Lean invocation. The source supplies the actual-canonical and own-width attachments.",
  native_actions:0,graph_recomputations:0,accepted_proof_replays:0
 };
}
