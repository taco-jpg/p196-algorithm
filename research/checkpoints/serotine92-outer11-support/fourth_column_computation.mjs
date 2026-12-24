import {readFileSync} from "node:fs";
const third=JSON.parse(readFileSync(new URL("./third_column_computation.json",import.meta.url),"utf8"));
const result=(()=>{
const traces = third.traces.filter(t => t.passesIncomingBound);
const rows = [];
for (const t of traces) {
  const lowU = Math.floor((t.x + Math.floor(t.a / 10)) / 10);
  const lowT = Math.floor((t.y + Math.floor(t.b / 10)) / 10);
  const lowR = Math.floor((t.v + Math.floor(t.c / 10)) / 10);
  for (let d=0;d<=18;d++) for(let p=0;p<=1;p++) for(let q=0;q<=1;q++) for(let r=0;r<=1;r++) {
    if (Math.floor((d+p)/10)!==t.hn) continue;
    const e=(d+lowU)%10+(d+p)%10;
    if (Math.floor((e+q)/10)!==t.kn) continue;
    const f=(e+lowT)%10+(e+q)%10;
    if (Math.floor((f+r)/10)!==t.jn) continue;
    const g=(f+lowR)%10+(f+r)%10;
    const extremal=t.a===t.x+2;
    rows.push({...t,d,e,f,g,p,q,r,lowU,lowT,lowR,extremal,passesPendingRigidity:!extremal||d>=9});
  }
}
const groups=[0,2,3,9,11,14].map(z=>{
  const before=rows.filter(t=>t.z===z);
  const after=before.filter(t=>t.passesPendingRigidity);
  const thirdBefore=[...new Set(before.map(t=>t.w))].sort((a,b)=>a-b);
  const thirdAfter=[...new Set(after.map(t=>t.w))].sort((a,b)=>a-b);
  return {z,beforeCount:before.length,afterCount:after.length,thirdBefore,thirdAfter,removedThird:thirdBefore.filter(w=>!thirdAfter.includes(w))};
});
return {status:"COMPUTATIONAL_ONLY_WITH_PENDING_RIGIDITY",rows,groups};
})();
process.stdout.write(JSON.stringify(result)+"\n");
