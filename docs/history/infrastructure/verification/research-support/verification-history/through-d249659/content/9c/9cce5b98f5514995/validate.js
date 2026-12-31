function validate(old,corrected,prior,actual) {
 const rows=actual.result.find(r=>r.target.join(",")==="10,9,0");
 const checks=[]; const check=(passed,name,detail=null)=>checks.push({name,passed:!!passed,detail});
 check(corrected.replace("carry(C,c)===b&&digit(A,0)+1","carry(C,c)===b&&p===1&&digit(A,0)+1")===old,"single guard deletion has exact inverse");
 check(old.length-corrected.length===7,"only seven ASCII bytes removed");
 for(const c of [0,1])check(rows.modes.growing.some(r=>JSON.stringify(r)===JSON.stringify({source:[9,9,10],upper:[1,1,c],lower:[0,0,0]})),"previously omitted exact G profile retained for c="+c);
 check(rows.growing_rows===2,"1090 has both growing carry rows");
 check(prior.result.find(r=>r.target.join(",")==="10,9,0").growing_rows===0,"frozen original incorrectly reported no G1090 rows");
 check(actual.result.every((r,i)=>JSON.stringify(r.modes.nongrowing)===JSON.stringify(prior.result[i].modes.nongrowing)),"all nongrowing rows are unchanged");
 check(actual.result.every((r,i)=>prior.result[i].modes.growing.every(o=>r.modes.growing.some(n=>JSON.stringify(n)===JSON.stringify(o)))),"all previously retained growing rows remain");
 check(actual.result.every(r=>r.modes.growing.every(x=>{
  const [A,B,C]=x.source,[a,b,c]=x.upper,[zero,p,q]=x.lower;
  return zero===0&&p===Math.floor(A/10)&&q===Math.floor((B+p)/10)&&
  Math.floor((A+a)/10)===1&&Math.floor((B+b)/10)===a&&Math.floor((C+c)/10)===b&&
  A%10+1===r.target[0]&&(B+p)%10+(A+a)%10===r.target[1]&&(C+q)%10+(B+b)%10===r.target[2];
 })),"every corrected growing row satisfies the displayed original arithmetic equations");
 check(actual.result.length===prior.result.length&&JSON.stringify(actual.result.map(r=>r.target))===JSON.stringify(prior.result.map(r=>r.target)),"target list/order unchanged");
 return {schema:"p196.low1090.diagnostic-guard-correction-checks.v1",passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,checks,native_actions:0};
}
