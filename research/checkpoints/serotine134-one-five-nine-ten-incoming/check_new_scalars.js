function checkNewScalars(){
 const out=[];
 for(const kind of ["third9","fourth10"]){
  let states=0,satisfying=0;const witnesses=[],counterexamples=[];
  for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)for(let x=0;x<=18;x++){
   states++;
   const oldBase=kind==="third9"?4:5,target=kind==="third9"?9:10;
   if(b!==Math.floor((x+c)/10)||target!==(x+a)%10+(oldBase+9*a+b)%10)continue;
   satisfying++;const row={a,b,c,x};witnesses.push(row);
   if(x!==5+9*b||Math.floor((x+a)/10)!==b)counterexamples.push(row);
  }
  out.push({name:kind,states,satisfying,witnesses,counterexamples});
 }
 return {schema:"p196-one-five-nine-ten-new-two-scalar-diagnostic-v1",status:out.every(x=>x.counterexamples.length===0)?"FINITE_DIAGNOSTIC_PASS":"FAIL",scope:"Only the two new scalar implications; no existing donor or orbit suite.",results:out,total_states:out.reduce((s,x)=>s+x.states,0),total_satisfying:out.reduce((s,x)=>s+x.satisfying,0),counterexamples:out.flatMap(x=>x.counterexamples),native_acceptance:false};
}
