return function enumerate(input) {
"use strict";
const rows=[],checks=[];
let visited=0;
const max=input.source_column_max;
for(let p1=0;p1<=max;p1++)for(let p2=0;p2<=max;p2++)for(let p3=0;p3<=max;p3++)for(let p4=0;p4<=max;p4++)for(let f5=0;f5<=1;f5++){
 visited++;
 const p=[15,p1,p2,p3,p4],f=[null,null,null,null,null,f5];
 for(let i=4;i>=1;i--)f[i]=Math.floor((p[i]+f[i+1])/10);
 const c=[0,1];for(let i=1;i<=4;i++)c[i+1]=Math.floor((p[i]+c[i])/10);
 const out=[6];for(let i=1;i<=4;i++)out[i]=(p[i]+c[i])%10+(p[i-1]+f[i])%10;
 if(f.slice(1).some(x=>x<0||x>1)||out[1]!==6||out[2]!==6||![9,14].includes(out[3])||![10,11].includes(out[4]))continue;
 rows.push({q3:out[3],u:out[4]-10,p,far:f.slice(1),low:c.slice(1),output:out});
}
function check(name,predicate){const bad=rows.filter(r=>!predicate(r));checks.push({name,status:bad.length?"FAIL":"PASS",counterexamples:bad});}
check("p1 is0 or9",r=>[0,9].includes(r.p[1]));
check("p2 is6 or15",r=>[6,15].includes(r.p[2]));
check("p1=9 implies p2=15",r=>r.p[1]!==9||r.p[2]===15);
check("q3=9 implies p3 is3 or12",r=>r.q3!==9||[3,12].includes(r.p[3]));
check("q3=9 implies p4 is7+u or16+u",r=>r.q3!==9||[7+r.u,16+r.u].includes(r.p[4]));
check("q3=14 implies p3 is8 or17",r=>r.q3!==14||[8,17].includes(r.p[3]));
check("q3=14 implies p4 is2+u or11+u",r=>r.q3!==14||[2+r.u,11+r.u].includes(r.p[4]));
const families={};
for(const r of rows){
 const k=JSON.stringify({q3:r.q3,u:r.u,p:r.p});
 if(!families[k])families[k]={q3:r.q3,u:r.u,p:r.p,profiles:[]};
 families[k].profiles.push({far:r.far,low:r.low});
}
return {schema:"p196-growing666-local-equations-result-v1",status:checks.some(c=>c.status==="FAIL")?"COUNTEREXAMPLE_FOUND":"ALL_PROPOSED_NECESSARY_FAMILIES_HOLD",visited,rows,checks,counts:{profiles:rows.length,prefix_families:Object.keys(families).length},families:Object.values(families),qualification:"Complete finite local necessary-condition calculation only. No actual196 occurrence, all-word lift, incoming-G exclusion or native Lean check is inferred."};
};