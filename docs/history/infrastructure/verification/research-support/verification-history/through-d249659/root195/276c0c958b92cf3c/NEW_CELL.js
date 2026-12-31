"use strict";
const rows=[],checks=[],ok=(id,p)=>checks.push({id,pass:!!p});
for(let x=0;x<=9;x++)for(let b=0;b<2;b++){
 const a=Math.floor((x+1)/10), high=Math.floor((x+b)/10), y=2*x+1+b-10*a;
 if(high===0&&0<=y&&y<=9)rows.push({x,a,b,y});
}
ok("ten-new-local-cells",rows.length===10);
ok("exact-current-values",JSON.stringify([...new Set(rows.map(r=>r.x))])==="[0,1,2,3,4,9]");
ok("neutral9-is-kept",JSON.stringify(rows.filter(r=>r.x===9))===JSON.stringify([{x:9,a:1,b:0,y:9}]));
ok("small-branch-low7zero",rows.filter(r=>r.x!==9).every(r=>r.x<=4&&r.a===0));
const lifted=[];
for(let older=9;older<=18;older++)if(rows.some(r=>r.x===older%10))lifted.push(older);
ok("older-source-exact-six-possible-values",JSON.stringify(lifted)==="[9,10,11,12,13,14]");
ok("center13-exact-three",JSON.stringify(lifted.filter(x=>x>=10&&x%2===0))==="[10,12,14]");
const withoutNextBound=[];
for(let x=0;x<=9;x++)for(let b=0;b<2;b++){const a=Math.floor((x+1)/10),high=Math.floor((x+b)/10),y=2*x+1+b-10*a;if(high===0)withoutNextBound.push({x,a,b,y});}
ok("next-high-zero-is-essential",withoutNextBound.some(r=>r.x===8&&r.y===17)&&!rows.some(r=>r.x===8));
return {schema:"p196-neutral17789-coupled-new-cell-v1",status:checks.every(c=>c.pass)?"PASS_NEW_LOCAL_EQUATIONS_ONLY":"FINDINGS",input_pairs:20,relations:"NgCell(x,low6=1,high6=0,y,a,b), x<=9 and y<=9; y<=9 follows from next row high6=0 by its physical reflected recurrence.",rows,possible_older_source7:lifted,center13_values:lifted.filter(x=>x>=10&&x%2===0),checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,qualification:"A new conditional one-cell check only. The next reflected-zero premise is essential. No old40 model, inverse layer, actual occurrence or Lean execution.",native_actions:0,old_model_recomputations:0};
