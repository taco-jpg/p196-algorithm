
function checkSelectedFourteenEighthLocal(){
 const rows=[],rejected=[],checks=[],expected={4:[5,9,14],13:[5,14],18:[5,6,7,8,14,15,16,17,18]};
 const q=x=>Math.floor(x/10),m=x=>x%10;
 let attempted=0;
 for(const dt of[4,13,18])for(let dv=0;dv<=18;dv++)for(const df8 of[0,1])for(const ef8 of[0,1])for(const ff8 of[0,1]){
  attempted++;
  const et=m(dt+1)+m(14+q(dt+q(dv+df8)));
  const ev=m(dv+q(dt+1))+m(dt+q(dv+df8));
  const fv=m(ev+q(et))+m(ev+ef8);
  const r={dt,dv,et,ev,fv,df8,ef8,ff8};
  if(q(ev+ef8)!==1||q(fv+ff8)!==1){rejected.push({...r,reason:q(ev+ef8)!==1?"E_REVERSE_PORT":"F_REVERSE_PORT"});continue;}
  rows.push(r);
 }
 const check=(name,pass)=>checks.push({name,pass:!!pass});
 check("all3 conditional branches and complete bounded domain",attempted===456);
 check("all exact conditional scalar outputs",rows.every(r=>expected[r.dt].includes(r.dv)));
 for(const dt of[4,13,18])check("exact local eighth projection for dt"+dt,JSON.stringify([...new Set(rows.filter(r=>r.dt===dt).map(r=>r.dv))].sort((a,b)=>a-b))===JSON.stringify(expected[dt]));
 check("D seventh18 preserves E seventh14 and ordinary carry1",rows.filter(r=>r.dt===18).every(r=>r.et===14&&q(r.et)===1));
 check("D seventh4or13 preserves E seventh9 and ordinary carry0",rows.filter(r=>r.dt!==18).every(r=>r.et===9&&q(r.et)===0));
 check("neutral D eighth9 branch retains correlated incoming bit",rows.filter(r=>r.dt===4&&r.dv===9).every(r=>r.df8===1&&r.ef8===1&&r.ff8===1));
 return {schema:"p196.selected14-eighth.distinct-local-check.v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,attempted,retained:rows.length,rejected:rejected.length,rows,rejected_rows:rejected,groups:Object.fromEntries([4,13,18].map(dt=>[dt,{count:rows.filter(r=>r.dt===dt).length,eighth_values:[...new Set(rows.filter(r=>r.dt===dt).map(r=>r.dv))].sort((a,b)=>a-b)}])),scope:"Fresh exhaustive check of this new eight-variable scalar contract at its three conditional dt values. Other dt values make all conclusions vacuous. No old finite layer, actual orbit, parent theorem proof, or provider/native action is replayed."};
}
return checkSelectedFourteenEighthLocal;
