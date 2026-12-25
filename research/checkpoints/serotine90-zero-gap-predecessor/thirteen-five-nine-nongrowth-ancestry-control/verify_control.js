function verifyEvenCenterEleven(root) {
  function step(row){
    const cuts=[0],digits=[];
    for(const x of row){const y=x+cuts[cuts.length-1];digits.push(y%10);cuts.push(Math.floor(y/10));}
    if(cuts[cuts.length-1])digits.push(cuts[cuts.length-1]);
    return {clock:cuts[cuts.length-1],cuts,digits,next:digits.map((x,i)=>x+digits[digits.length-1-i])};
  }
  const rows=[root.initial],steps=[];
  for(let i=0;i<4;i++){const x=step(rows[rows.length-1]);steps.push(x);rows.push(x.next);}
  const values=rows.map(row=>row.reduce((s,d,i)=>s+BigInt(d)*10n**BigInt(i),0n).toString());
  if(JSON.stringify(rows)!==JSON.stringify(root.rows))throw Error("complete rows");
  if(JSON.stringify(steps.map(({clock,cuts,next})=>({clock,cuts,next})))!==JSON.stringify(root.steps))throw Error("all carries and joins");
  if(JSON.stringify(values)!==JSON.stringify(root.weighted_values))throw Error("weighted values");
  const seedDigits=[1,0,7,0,9,2,9,9,9,9,1,5];
  const seed=seedDigits.reduce((s,d,i)=>s+BigInt(d)*10n**BigInt(i),0n);
  if(seedDigits.some((x,i)=>x+seedDigits[11-i]!==rows[0][i]))throw Error("canonical pair realization");
  const sequence=[seed.toString(),...values],reverse=n=>BigInt(n.toString().split("").reverse().join(""));
  const numericJoins=sequence.slice(0,-1).map((n,i)=>BigInt(n)+reverse(BigInt(n))===BigInt(sequence[i+1]));
  if(numericJoins.some(x=>!x))throw Error("numeric reverse-add");
  const mod11=sequence.map(n=>Number(BigInt(n)%11n)),mod3=sequence.map(n=>Number(BigInt(n)%3n));
  if(mod11.some(x=>x!==0)||mod3.join(",")!=="1,2,1,2,1,2")throw Error("residues");
  const admissible=rows.every(row=>row.length>0&&row[0]>0&&row.every((x,i)=>x>=0&&x<=18&&x===row[row.length-1-i]&&(i!==row.length-1-i||x%2===0)));
  if(!admissible)throw Error("admissibility");
  return {rows,steps,values,seedDigits,seed:seed.toString(),sequence,numericJoins,mod11,mod3,admissible};
}
