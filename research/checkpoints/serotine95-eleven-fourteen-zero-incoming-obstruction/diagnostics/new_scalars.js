function checkNewElevenZeroScalars(){
 const out={schema:"p196-eleven-fourteen-zero-new-scalars-v1",assignments:0,antecedents:0,failures:[],groups:{}};
 const cell=(x,lo,hi,y,a,b)=>a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
 for(const [name,lo,hi,y]of [["ng_eleven_head",0,0,11],["ng_fourteen_second",0,1,14],["ng_zero_third_impossible",1,0,0]]){
  const g=out.groups[name]={assignments:0,antecedents:0};
  for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++){
   out.assignments++;g.assignments++;if(!cell(x,lo,hi,y,a,b))continue;out.antecedents++;g.antecedents++;
   const ok=name==="ng_eleven_head"?x===5&&a===0&&b===1:name==="ng_fourteen_second"?x===17&&a===1&&b===0:false;if(!ok)out.failures.push({name,x,a,b});
  }
 }
 out.native_acceptance=false;out.accepted_predicate_censuses_rerun=0;return out;
}
