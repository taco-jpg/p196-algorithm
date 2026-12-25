"use strict";
// One directly constructed witness. No search or orbit iteration.
// Original Control source c8d49502c88190a2303c140be6ecf1bf260d715d.
const originalQ = [9,9,10,9,9,9,9,9,4,8,7,5,9,13,2,2,13,9,5,7,8,4,9,9,9,9,9,10,9,9];
const originalG = [10,9,0,0,9,9,9,9,14,12,15,12,15,3,6,4,6,3,15,12,15,12,14,9,9,9,9,0,0,9,10];
const half = [18,0,9,9,9,9,9,9,14,3,4,1,8,5,6];
const p = [...half, ...half.slice(0,-1).reverse()];
const q = [...originalQ];
q[14] = 11;
q[15] = 11;
function step(row) {
  const carry = [0], output = [];
  for (let i=0; i<row.length; i++) {
    const sum = row[i] + carry[i];
    output.push(sum % 10);
    carry.push(Math.floor(sum / 10));
  }
  if (carry.at(-1) !== 0) output.push(carry.at(-1));
  return {carry, output, width:output.length,
    next:output.map((x,i)=>x+output[output.length-1-i])};
}
function value(row) {
  return row.reduce((s,x,i)=>s+BigInt(x)*10n**BigInt(i),0n);
}
function admissible(row) {
  return row.length>0 && row[0]>0 && row.every((x,i)=>
    Number.isInteger(x) && x>=0 && x<=18 &&
    x===row[row.length-1-i] &&
    (i!==row.length-1-i || x%2===0));
}
const pStep=step(p), qStep=step(q);
const checks={
  pAdmissible:admissible(p), qAdmissible:admissible(q),
  pWidth29:p.length===29,
  pGrowth:pStep.carry.at(-1)===1 && pStep.width===30,
  pToQ:JSON.stringify(pStep.next)===JSON.stringify(q),
  qGrowth:qStep.carry.at(-1)===1 && qStep.width===31,
  qToOriginalG:JSON.stringify(qStep.next)===JSON.stringify(originalG),
  unchangedExceptCentres:q.every((x,i)=>i===14||i===15||x===originalQ[i]),
  pMod9:value(p)%9n===4n, qMod9:value(q)%9n===8n,
  qNotDivisibleBy3:value(q)%3n===2n,
  qMod11:value(q)%11n===0n
};
if(Object.values(checks).some(x=>x!==true)) throw new Error("Witness mismatch");
console.log(JSON.stringify({
  status:"CONSTRUCTED_FINITE_WITNESS_NOT_LEAN_ACCEPTANCE",
  p,q,pCarry:pStep.carry,qCarry:qStep.carry,
  pOutput:pStep.output,qOutput:qStep.output,
  pValue:value(p).toString(),qValue:value(q).toString(),
  originalG,checks
},null,2));
