"use strict";
// New bounded sixth emission; no inherited orbit inverse/table is evaluated.
const rows=[];
for(let x=0;x<=9;x++){const sum=x+1,low=Math.floor(sum/10),v=sum-10*low+9;rows.push({x,v,low,conditionalRetained:x!==2});}
const checks=[],ok=(id,pass)=>checks.push({id,pass});
ok("ten-inputs",rows.length===10);
ok("literal-emission-map",JSON.stringify(rows.map(r=>r.v))==="[10,11,12,13,14,15,16,17,18,9]");
ok("unique-preimage-of12",JSON.stringify(rows.filter(r=>r.v===12).map(r=>r.x))==="[2]");
ok("neutral9-retained",rows[9].v===9&&rows[9].conditionalRetained);
const retained=rows.filter(r=>r.conditionalRetained);
ok("retained-bounds",retained.every(r=>r.v>=9&&r.v<=18&&r.v!==12));
ok("low-nonneutral-exact",JSON.stringify(retained.filter(r=>r.v<=11&&r.v!==9).map(r=>[r.x,r.v]))==="[[0,10],[1,11]]");
ok("low-branch-input-bound",retained.filter(r=>r.v<=11&&r.v!==9).every(r=>r.x===r.v-10&&r.x<=1));
ok("all-high-residuals-retained",JSON.stringify(retained.filter(r=>r.v>=13).map(r=>r.v))==="[13,14,15,16,17,18]");
return {schema:"p196-2113-sixth-emission-independent-check-v1",scope:"New ten-value equation only. Removing x=2 is conditional on pending119119 theorem; retained values do not assert actual occurrence.",rows,checks,passed:checks.filter(r=>r.pass).length,failed:checks.filter(r=>!r.pass).length,native_actions:0,old_certificate_executions:0};
