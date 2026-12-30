function checkPriorEighth() {
  let tested=0,highCases=0,compatible=0;
  const values=new Set(),bad=[];
  for(let U=0;U<=19;U++)for(let e=0;e<=1;e++)for(let f=0;f<=1;f++)for(let g=0;g<=1;g++)for(let h=0;h<=1;h++){
    tested++;
    if(Math.floor((U+e)/10)!==1)continue;
    highCases++;
    const M=(U+1)%10+(U+e)%10;
    const V=M%10+Math.floor((M+f)/10)%10;
    const B=V%10+(V+g)%10;
    const A=B%10+(4+Math.floor((B+h)/10))%10;
    if(A<10)continue;
    compatible++;values.add(U);
    if(U<11||U===12)bad.push({U,e,f,g,h,M,V,B,A});
  }
  if(bad.length)throw new Error(JSON.stringify(bad));
  return {status:"PASS_SCALAR_FORMULA_ONLY",tested,highCases,compatible,possibleU:[...values].sort((a,b)=>a-b),counterexamples:bad,scope:"New finite scalar lemma only; no caps census/native acceptance."};
}

console.log(JSON.stringify(checkPriorEighth(),null,2));
