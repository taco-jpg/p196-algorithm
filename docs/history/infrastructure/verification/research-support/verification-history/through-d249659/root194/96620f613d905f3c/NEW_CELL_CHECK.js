"use strict";
// New sixth-cell algebra only. Existing orbit/table certificates are not executed.
const tuples=[];
for (let a=0;a<2;a++) {
  const b=1-a;
  for(let x=0;x<=18;x++)for(let far=0;far<2;far++){
    const low=Math.floor((x+b)/10);
    if(a!==Math.floor((x+far)/10))continue;
    const v=2*x+b+far-10*(low+a);
    if(v<0||v>2||low>1)continue;
    tuples.push([a,b,x,low,far,v]);
  }
}
const expected=[[0,1,0,0,0,1],[0,1,0,0,1,2],[1,0,10,1,0,0],[1,0,10,1,1,1],[1,0,11,1,0,2]];
const retained=tuples.filter(([a,,x])=>a===0?x>=1:x<=10);
const checks=[];
const check=(id,pass)=>checks.push({id,pass});
check("exact-five-independent-tuples",JSON.stringify(tuples)===JSON.stringify(expected));
check("a0-source-sixth-zero",tuples.filter(r=>r[0]===0).every(r=>r[2]===0));
check("a0-strict-small-cut-conditional",retained.every(r=>r[0]!==0));
check("a1-upper-cut-removes-only-eleven",tuples.filter(r=>r[0]===1&&r[2]>10).length===1&&tuples.filter(r=>r[0]===1&&r[2]>10)[0][5]===2);
check("exact-two-retained",JSON.stringify(retained)===JSON.stringify(expected.slice(2,4)));
check("sixth-and-ports",retained.every(([a,b,x,l,h,v])=>a===1&&b===0&&x===10&&l===1&&h===v&&v<=1));
const widthCases=[];
for(const n of [10,11,12])for(const row of retained){
 const [, , ,low6,far6,v]=row,ports=[[5,0],[6,low6],[n-5,1],[n-6,far6]];
 const values=new Map();let consistent=true;
 for(const [index,value]of ports){if(values.has(index)&&values.get(index)!==value)consistent=false;values.set(index,value);}
 widthCases.push({n,v,consistent});
}
check("width10-impossible",widthCases.filter(r=>r.n===10).every(r=>!r.consistent));
check("width11-only-v0",JSON.stringify(widthCases.filter(r=>r.n===11&&r.consistent).map(r=>r.v))==="[0]");
check("width12-only-v1",JSON.stringify(widthCases.filter(r=>r.n===12&&r.consistent).map(r=>r.v))==="[1]");
check("both-v0-v1-not-globally-excluded",new Set(retained.map(r=>r[5])).size===2);
return {schema:"p196-119119-gap-new-cell-independent-check-v1",qualification:"Bounded new cell and physical-index consistency only; pending imported cuts are explicit assumptions. Consistency is not actual orbit occurrence.",tuples,retained,widthCases,checks,passed:checks.filter(r=>r.pass).length,failed:checks.filter(r=>!r.pass).length,native_actions:0,old_certificate_executions:0};
