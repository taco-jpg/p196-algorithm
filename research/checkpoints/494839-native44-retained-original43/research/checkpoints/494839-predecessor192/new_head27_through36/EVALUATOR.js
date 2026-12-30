function evaluateNewCodeOneHead27(input) {
"use strict";
  const getD=(xs,i,fallback=0)=>i<xs.length?xs[i]:fallback;
  const leftRow=t=>getD(input.left_rows,t%8,[]);
  const clock=t=>t%2===0?1:0;
  const advance=t=>t%4===0?1:0;
  const cut=t=>Math.floor((t+3)/4);
function norm(xs,inward) {
    let carry=inward; const digits=[];
    for(const x of xs){digits.push((x+carry)%10);carry=Math.floor((x+carry)/10);}
    return {digits,carry};
  }
function leftLow(t,j) {
    const r=leftRow(t),c=norm(r.concat(r),0).carry;
    return norm(r.slice(0,j%20),c).carry;
  }
function leftHigh(t,j) {
    const r=leftRow(t),rev=r.slice().reverse();
    const c=norm(rev.concat(rev),0).carry;
    return norm(r.slice(j%20).reverse(),c).carry;
  }
  const leftHighDigit=(t,j)=>(getD(leftRow(t),j%20)+leftHigh(t,j+1))%10;
function partialRaw(t,src,inward) {
    const low=norm(src,leftLow(t,cut(t))).digits;
    const high=norm(src.slice().reverse(),inward).digits.reverse();
    return src.map((_,i)=>getD(low,i)+(clock(t)===0?getD(high,i):
      i===0?leftHighDigit(t,cut(t)+19):getD(high,i-1)));
  }
if(input.schema!=="p196-code1-third-new-head27-input-v1"||input.phase_from!==27||input.phase_to!==36||JSON.stringify(input.head)!=="[14,13,6,4,6,5,2,8,13,9,8,5]")throw Error("fixed new head");
const started=Date.now(),layers=[{phase:27,depth:12,rows:[input.head]}],transitions=[];
let rows=[input.head],depth=12,count=0;
for(let phase=27;phase<36;phase++){
 if(Date.now()-started>15000)return {status:"PARTIAL_WALL",layers,transitions,pairs:count};
 const targetDepth=depth-advance(phase),next=new Map();
 for(let j=0;j<rows.length;j++)for(const inward of [0,1]){
  if(count>=1022)throw Error("fixed pair bound");
  const source=rows[j],raw=partialRaw(phase,source,inward),target=raw.slice(advance(phase)).slice(0,targetDepth);
  if(target.length!==targetDepth||target.some(x=>!Number.isSafeInteger(x)||x<0||x>18))throw Error("natural row");
  transitions.push({phase,source_index:j,source,inward,raw,target});count++;
  next.set(JSON.stringify(target),target);
 }
 rows=[...next.values()];depth=targetDepth;layers.push({phase:phase+1,depth,rows});
}
return {schema:"p196-code1-third-new-head27-result-v1",status:"COMPLETE",input,scope:{from:27,to:36,initial_depth:12,final_depth:10,gate_filters:0,edge_filters:0,guard_filters:0},layers,transitions,pairs:count,phase36_fourth_values:[...new Set(rows.map(q=>q[4]))].sort((a,b)=>a-b),elapsed_ms:Date.now()-started,qualification:"Necessary forward overapproximation only. Each step permits both actual inlet bits; no actual cap existence, provider inclusion or global conclusion asserted. Distinct from all old six residual heads; no old graph replay.",native_invocations:0};
}