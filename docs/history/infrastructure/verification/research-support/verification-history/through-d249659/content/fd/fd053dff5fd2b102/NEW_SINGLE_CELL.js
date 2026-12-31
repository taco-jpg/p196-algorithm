"use strict";
const rows=[];
for(let x=0;x<=18;x++)for(let b=0;b<2;b++){
  if(Math.floor((x+b)/10)!==1)continue;
  rows.push({x,b,low7:Math.floor(x/10),current7:x%10,delay:(x+b)%10});
}
const center=rows.filter(r=>r.b===0&&r.x%2===0);
const checks=[];
const ok=(id,p)=>checks.push({id,pass:!!p});
ok("complete-local19",rows.length===19);
ok("bounds9to18",rows.every(r=>9<=r.x&&r.x<=18));
ok("current-residue-at-most9",rows.every(r=>0<=r.current7&&r.current7<=9));
ok("neutral9-kept-exactly",JSON.stringify(rows.filter(r=>r.x===9))===JSON.stringify([{x:9,b:1,low7:0,current7:9,delay:0}]));
ok("large10to18",rows.filter(r=>r.x>=10).length===18&&rows.filter(r=>r.x>=10).every(r=>r.low7===1&&r.current7===r.x-10&&r.current7<=8));
ok("center13-exact-five",JSON.stringify(center.map(r=>r.x))==="[10,12,14,16,18]");
ok("center13-ports",center.every(r=>r.b===0&&r.low7===1&&r.current7<=8));
ok("physical-reverse-is-essential",Math.floor((8+1)/10)===0&&!rows.some(r=>r.x===8));
return {schema:"p196-neutral17789-seventh-new-single-cell-v1",status:checks.every(c=>c.pass)?"PASS_NEW_LOCAL_EQUATIONS_ONLY":"FINDINGS",equation:"1=floor((x+b)/10), 0<=x<=18, b in{0,1}; low6=0, previous source column9 and reflected6=1 give current7=x mod10.",input_assignments:38,rows,center13: center,checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,qualification:"Only this new single-cell implication was enumerated. No predecessor graph, old40 physical model computation, orbit occurrence, or Lean proof result is asserted.",old_model_recomputations:0,native_actions:0};
