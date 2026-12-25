function realizePairColumns(columns) {
  const L=columns.length,d=Array(L).fill(0);
  for(let i=0;i<Math.floor(L/2);i++){
    const x=columns[i],hi=Math.min(9,x);
    d[i]=x-hi;d[L-1-i]=hi;
  }
  if(L%2) {const x=columns[(L-1)/2];if(x%2)throw Error("Odd centre");d[(L-1)/2]=x/2;}
  if(d[L-1]===0)throw Error("Leading zero");
  return d;
}
function physicalPairStep(columns) {
  const L=columns.length,c=[0],out=[];
  for(let i=0;i<L;i++){const x=columns[i]+c[i];out.push(x%10);c.push(Math.floor(x/10));}
  if(c[L])out.push(c[L]);
  return {width:L,carry:c,terminal:c[L],digits:out,nextWidth:out.length,next:out.map((x,i)=>x+out[out.length-1-i])};
}
function digitValue(d) {return BigInt(d.slice().reverse().join("")).toString();}
function numericReverseAdd(n) {return (BigInt(n)+BigInt(n.split("").reverse().join(""))).toString();}
function makeIncomingLift(witness,candidate) {
  const S=candidate.columns,parentDigits=realizePairColumns(S),parent=digitValue(parentDigits),ps=physicalPairStep(S),reached=digitValue(ps.digits);
  const q=witness.rows[0].row,numbers=[parent,reached,...witness.numbers.slice(1)];
  const checks={
    sourceSymmetric:S.every((x,i)=>x===S[S.length-1-i]),
    sourceRange:S.every(x=>0<=x&&x<=18),sourceLeading:S[0]>0,
    sourceCentre:S[Math.floor(S.length/2)]%2===0,
    sourceCanonical:parentDigits.every(x=>0<=x&&x<=9)&&parentDigits[parentDigits.length-1]>0,
    sourceColumnIdentity:parentDigits.every((x,i)=>x+parentDigits[parentDigits.length-1-i]===S[i]),
    parentNongrowth:ps.terminal===0&&ps.nextWidth===47,
    reachedColumnIdentity:JSON.stringify(ps.next)===JSON.stringify(q),
    literalParentStep:numericReverseAdd(parent)===reached,
    sameOldSecondNumber:numericReverseAdd(reached)===witness.numbers[1],
    allNumericSteps:numbers.slice(0,-1).every((n,i)=>numericReverseAdd(n)===numbers[i+1]),
    allDivisibleEleven:numbers.every(n=>BigInt(n)%11n===0n),
    allNonzeroModNine:numbers.every(n=>BigInt(n)%9n!==0n),
    onlyLastPalindrome:numbers.slice(0,-1).every(n=>n!==n.split("").reverse().join(""))&&numbers[numbers.length-1]===numbers[numbers.length-1].split("").reverse().join("")
  };
  return {parentColumns:S,parentDigits,parent,reachedDigits:ps.digits,reached,physical:ps,targetColumns:q,numbers,residues:numbers.map(n=>({mod9:Number(BigInt(n)%9n),mod11:Number(BigInt(n)%11n),mod99:Number(BigInt(n)%99n)})),checks,allChecks:Object.values(checks).every(Boolean)};
}
