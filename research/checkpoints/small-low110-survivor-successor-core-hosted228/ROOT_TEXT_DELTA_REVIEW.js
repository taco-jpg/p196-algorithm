function reviewTextDeltas228(files,delta){
 const rows=[],eq=(a,b)=>a===b;
 for(const kind of ["runner","workflow"]){
  const g=delta[kind],name=kind==="runner"?"HOSTED_RUNNER.py":"HOSTED_WORKFLOW.yml.txt";
  const original=files["reference/baseline223/"+name],candidate=files[name];
  for(const reverse of [false,true]){
   let text=reverse?candidate:original;
   const ops=reverse?[...g.operations].reverse():g.operations;
   for(const op of ops){
    const from=reverse?op.after:op.before,to=reverse?op.before:op.after;
    if(!from)throw Error("Empty delta preimage");
    const matches=text.split(from).length-1,pass=matches===op.count;
    rows.push({name:kind+"."+op.label+"."+(reverse?"inverse":"forward")+".multiplicity",pass,expected:op.count,actual:matches});
    if(!pass)throw Error("Text preimage mismatch "+kind+" "+op.label);
    text=text.split(from).join(to);
   }
   rows.push({name:kind+"."+(reverse?"inverse":"forward")+".whole_body",pass:eq(text,reverse?original:candidate)});
  }
 }
 return rows;
}