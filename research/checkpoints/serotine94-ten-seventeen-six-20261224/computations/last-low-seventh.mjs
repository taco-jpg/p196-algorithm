function enumerateFourthLow(){
 const result={schema:"p196-fourth-low-seventh-finite-v1",status:"COMPUTATIONAL_EVIDENCE_ONLY",theorems:[],p196:"UNRESOLVED"};
 for(const k of [2,4,9]){
 const rows=[];for(let a=0;a<19;a++)for(let v=0;v<2;v++){
 const quotient=Math.floor((a+v)/10),output=(a+1)%10+(a+v)%10,hypothesis=quotient===0&&output===k,conclusion=k===2?(a===0&&v===1):k===4?(a===1&&v===1):((a===4||a===9)&&v===0);
 rows.push({a,v,quotient,output,hypothesis,conclusion,counterexample:hypothesis&&!conclusion});}
 result.theorems.push({name:"finite_a_"+k,assignments:rows.length,compatible:rows.filter(r=>r.hypothesis).length,counterexamples:rows.filter(r=>r.counterexample).length,rows});}
 const rows=[];for(let x=0;x<19;x++)for(let u=0;u<2;u++)for(let v=0;v<2;v++){
 const quotient=Math.floor((x+v)/10),output=(x+1)%10+(11+u)%10,hypothesis=quotient===u&&output===1,conclusion=x===9&&u===0&&v===0;
 rows.push({x,u,v,quotient,output,hypothesis,conclusion,counterexample:hypothesis&&!conclusion});}
 result.theorems.push({name:"finite_x_one",assignments:rows.length,compatible:rows.filter(r=>r.hypothesis).length,counterexamples:rows.filter(r=>r.counterexample).length,rows});
 result.total_assignments=result.theorems.reduce((s,t)=>s+t.assignments,0);result.total_counterexamples=result.theorems.reduce((s,t)=>s+t.counterexamples,0);return result;
}
const result = enumerateFourthLow();
console.log(JSON.stringify(result,null,2));
