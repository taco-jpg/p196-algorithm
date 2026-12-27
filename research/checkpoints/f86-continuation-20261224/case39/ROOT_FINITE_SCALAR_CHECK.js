function checkCase39FiniteDomain() {
 const accepted=[], rejected=[], allowed=new Set([9,10,11,14]);
 for(let q=8;q<=18;q++) for(let r=0;r<=1;r++) for(let u=0;u<=1;u++) for(let v=0;v<=1;v++){
  const y=(q+1)%10+8+Math.floor((q+r)/10), e=Math.floor((y+u)/10);
  const z=(y+1)%10+(y+u)%10, f=Math.floor((z+v)/10);
  const premises=y<=18&&z<=18&&2*e+f<=2&&(z+1)%10+(z+v)%10<=9;
  const row={q,r,u,v,y,e,z,f};
  if(premises) accepted.push({...row,conclusion:allowed.has(q)}); else rejected.push(row);
 }
 return {domain_size:accepted.length+rejected.length,satisfying_count:accepted.length,satisfying_q:[...new Set(accepted.map(x=>x.q))].sort((a,b)=>a-b),counterexamples:accepted.filter(x=>!x.conclusion),witnesses:accepted,exhaustive_for_stated_bounded_scalar_inputs:true,Lean_execution:0,native_acceptance:false};
}
