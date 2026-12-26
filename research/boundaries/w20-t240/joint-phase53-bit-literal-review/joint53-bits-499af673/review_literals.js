function reviewJoint53LiteralPacket(mapping, receipt, payload) {
  const phases=[53,133,213], expectedIds=[[1220,1221],[3060,3061],[4900,4901]];
  if(mapping.bindings.length!==3 || receipt.bindings.length!==3) throw Error("binding count");
  const triples=[],clauses=[];
  for(let j=0;j<3;j++){
    const b=mapping.bindings[j];
    if(b.phase!==phases[j] || JSON.stringify(b.columns)!=="[1,2]") throw Error("coordinate binding");
    if(JSON.stringify(b.finite_ids)!==JSON.stringify(expectedIds[j])) throw Error("finite IDs");
    if(b.finite_ids[0]!==23*b.phase+1 || b.finite_ids[1]!==23*b.phase+2) throw Error("actual row offsets");
    const [a,b3,b4]=[b.full_bits[0][2],b.full_bits[1][3],b.full_bits[1][4]];
    const rows=[[a,-b3],[a,-b4],[-a,b3,b4]];
    if(JSON.stringify([a,b3,b4])!==JSON.stringify(b.selected_literals)) throw Error("bit selection");
    if(JSON.stringify(rows)!==JSON.stringify(b.normalized_clauses)) throw Error("clause signs");
    if(JSON.stringify(b)!==JSON.stringify(receipt.bindings[j])) throw Error("receipt binding");
    triples.push([a,b3,b4]);clauses.push(...rows);
  }
  if(new Set(triples.flat()).size!==9 || !triples.flat().every(n=>Number.isInteger(n)&&n>1&&n<=306606)) throw Error("literal identity");
  const expected="c INACTIVE Joint53 bit projection; accepted joint support, bit-leaf gate pending\np cnf 306606 9\n"+clauses.map(c=>c.join(" ")+" 0\n").join("");
  if(payload!==expected || payload.length!==242) throw Error("payload bytes");
  if(receipt.clauses!==9 || receipt.new_variables!==0 || receipt.payload_bytes!==242) throw Error("packet scope");
  return {status:"PASS_SOURCE_AND_LITERAL_BINDING_REVIEW", phases, triples, clauses:9, bytes:242, new_variables:0, producer_controls_rerun:false, solver_calls:0, propagation_calls:0, compiler_calls:0};
}
