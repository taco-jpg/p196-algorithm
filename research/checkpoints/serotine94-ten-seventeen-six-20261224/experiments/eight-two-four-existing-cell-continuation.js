// Read-only bounded continuation of the existing230 necessary local cells.
// No whole-word search, predecessor expansion, or new prefix target.
export function inspectSavedEightTwoFour(input) {
  if(input.status!=="COMPUTATIONAL_NECESSARY_LOCAL_CELLS_ONLY"||input.cells.length!==230)
    throw new Error("Unexpected saved input");
  const selected=input.cells.filter(c=>c.c3===8&&(c.c4===2||c.c4===4));
  const existingRejected=[],existingRemaining=[];
  for(const cell of selected) {
    let reason=null;
    if(cell.head==="6318")reason="No6318 on supplied X->A";
    else if(cell.head==="683"&&cell.a3===15)reason="ShortRows on supplied Z->Y->X->A";
    else if(cell.head==="688"&&(cell.a3===0||cell.a3===1))reason="ShortRows on supplied Z->Y->X->A";
    if(reason)existingRejected.push({cell,reason});else existingRemaining.push(cell);
  }
  const proposedRemoved=existingRemaining.filter(c=>c.head==="688"&&c.a3===5&&c.a4<9);
  const proposedRemaining=existingRemaining.filter(c=>!(c.head==="688"&&c.a3===5&&c.a4<9));
  const arithmeticChecks=proposedRemaining.map(c=>({cell:c,
    inletEquality:c.ah5===c.bh4,
    B_equation:c.b4+1===c.c4+9*c.bh4,
    A_equation:2*(c.a4+1)===20*c.ah4+c.c4+8*c.bh4}));
  const tail=[];
  for(const c4 of[2,4])for(const ch5 of[0,1])for(const dh5 of[0,1])
    for(const eh5 of[0,1])for(const fh5 of[0,1]){
      const d4=c4%10+(c4+ch5)%10;
      const e4=(d4+1)%10+(d4+dh5)%10;
      const eh4=Math.floor((e4+eh5)/10);
      const f4=(e4+1)%10+(14+eh4)%10;
      const q4=f4%10+(f4+fh5)%10;
      if(Math.floor((c4+ch5)/10)!==0||Math.floor((d4+dh5)/10)!==0||
         Math.floor((f4+fh5)/10)!==0)continue;
      if(![9,10,11,14,15,16].includes(q4))continue;
      tail.push({c4,ch5,d4,dh5,e4,eh4,eh5,f4,fh5,q4});
    }
  let finiteChecked=0;const finiteFailures=[];
  for(let a=0;a<19;a++)for(const u of[0,1])for(const v of[0,1])
    for(const w of[0,1])for(const s of[0,1]){
      finiteChecked++;
      const b=(a+1)%10+(a+u)%10;
      const c=(b+s)%10+(1+9*s+v)%10;
      if(v!==Math.floor((b+w)/10)||!(c===2||c===4))continue;
      if(!(u===v&&b+1===c+9*v&&2*(a+1)===20*Math.floor((a+u)/10)+c+8*v))
        finiteFailures.push({a,u,v,w,s,b,c});
    }
  return {status:"COMPUTATIONAL_NECESSARY_LOCAL_CELLS_ONLY",
    counts:{input:230,selected:selected.length,existingRejected:existingRejected.length,
      existingRemaining:existingRemaining.length,proposedRemoved:proposedRemoved.length,
      proposedRemaining:proposedRemaining.length,tailAssignments:32,tailSurvivors:tail.length,
      finiteCertificateAssignments:finiteChecked},
    existingRejected,existingRemaining,proposedRemoved,proposedRemaining,
    arithmeticChecks,tail,finiteFailures,
    hypothesis:"The further688 removal requires the proposed generalized same-six-edge6885-small producer. All row eliminations require their supplied actual earlier edges.",
    interpretation:"Necessary local arithmetic cases; not ordinary trajectory realizability."};
}
