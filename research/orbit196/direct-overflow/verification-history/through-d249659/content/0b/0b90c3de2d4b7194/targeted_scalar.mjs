function run() {
  const F=(function(){function run() {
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
return run();})();
  const cases=[
    {head:[4,9,15,5,11],role:"selected current residual100"},
    {head:[2,4,17,12,5],role:"new nongrowing intermediate"},
    {head:[1,2,8,16,2],role:"new terminal fifth-two case"},
    {head:[13,5,9,15,5],role:"future boundary only"},
    {head:[13,5,9,15,14],role:"future boundary only"},
    {head:[6,12,14,7,2],role:"future boundary only"},
    {head:[6,12,14,7,7],role:"future boundary only"},
    {head:[3,6,7,3,11],role:"future boundary only"},
    {head:[3,6,7,3,13],role:"future boundary only"}
  ].map(x=>({...x,nongrowing:F.ng(x.head),growing:F.growing(x.head)}));
  const finalCell=[];
  for(let D=0;D<=18;D++)for(let u=0;u<2;u++)for(let f=0;f<2;f++)
    if(u===Math.floor((D+f)/10)&&11===(D+1)%10+(15+u)%10)
      finalCell.push({D,u,f,low:Math.floor((D+1)/10),back:Math.floor((5+9*u+f)/10)});
  function sample(R,u,f){
    const q=R===9?[13,5,9,15,14,15,9,5,13]:
      R===10?[13,5,9,15,5+9*u,5+9*u,15,9,5,13]:
      [13,5,9,15,5+9*u,10*f,5+9*u,15,9,5,13];
    const carry=[0];for(let i=0;i<R;i++)carry.push(Math.floor((q[i]+carry[i])/10));
    const output=Array.from({length:5},(_,i)=>i===0?1+q[0]%10:
      (q[i]+carry[i])%10+(q[i-1]+carry[R-i])%10);
    return {R,u,f,q,carry,output,low:carry.slice(1,6),
      far:[1,2,3,4,5].map(i=>carry[R-i]),
      palindromic:q.every((x,i)=>x===q[R-1-i]),
      even_center:R%2===0||q[(R-1)/2]%2===0,
      qualification:"Admissible scalar witness only, not actual orbit occurrence"};
  }
  const corners=[sample(9,1,1),sample(10,0,0),sample(10,1,1)];
  for(let u=0;u<2;u++)for(let f=0;f<2;f++)corners.push(sample(11,u,f));
  return {schema:"p196.residual100.targeted_scalar.v1",status:"FINITE_ORIGINAL_EQUATIONS_NOT_LEAN",
    domains:{source_columns:"0..18",carry_bits:"0..1"},
    cases,final_eleven_cell:finalCell,retained_corner_samples:corners,
    actual_occurrence_claim:false,global_graph_recomputation:false,
    native_actions:0,accepted_certificate_replays:0};
}
return run();
