const out=[];
for(let s=0;s<2;s++){
 const outputs=[1,0,15,10,14,9+s];
 let states=[{q:[10],low:[0,1],far:[1]}];
 for(let i=1;i<6;i++){
  const next=[];
  for(const st of states)for(let far=0;far<2;far++)for(let x=0;x<=18;x++){
   const prev=st.q[i-1],lo=st.low[i];
   if(st.far[i-1]!==Math.floor((prev+far)/10))continue;
   if((x+lo)%10+(prev+far)%10!==outputs[i])continue;
   next.push({q:[...st.q,x],low:[...st.low,Math.floor((x+lo)/10)],far:[...st.far,far]});
  }
  states=next;
 }
 for(const st of states)for(let h=0;h<2;h++)if(st.far[5]===Math.floor((st.q[5]+h)/10)){
  const b=st.far[3],f=st.far[4],k=st.far[5];
  out.push({s,b,f,k,h,q:st.q,low:st.low.slice(1),far:[...st.far.slice(1),h]});
 }
}
return {schema:"p196-fourth8-fifth18-local-cell-diagnostic-v1",scope:"Only the new private growing-prefix classification from the original quotient/remainder equations. Terminal bit at K-6 is explicit. No orbit or width-symmetry occurrence assertion.",profiles:out,count:out.length,zero_fifth_profiles:out.filter(p=>p.f===0).length,selected_fifth18_profiles:out.filter(p=>p.f===1).length,all_formulae:out.every(p=>JSON.stringify(p.q)===JSON.stringify([10,9,5,5+9*p.b,9+9*p.f,9*p.k+p.s])&&JSON.stringify(p.low)===JSON.stringify([1,1,0,p.b,p.f,p.k])&&JSON.stringify(p.far)===JSON.stringify([0,0,p.b,p.f,p.k,p.h])&&(p.f!==0||(p.b===0&&p.k===0))&&(p.k!==1||p.s+p.h>=1)),old_frontier_or_provider_rerun:false,native_actions:0};