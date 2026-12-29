function verify232A(f,B,H,C){
 const rows=[],add=(id,p,detail)=>rows.push({id,pass:!!p,...(detail===undefined?{}:{detail})}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const r=f["HOSTED_RUNNER.py"],w=f["HOSTED_WORKFLOW.yml.txt"],d=JSON.parse(f["EXACT_CONTROLLER_DELTA.json"]),i=JSON.parse(f["INPUT_BINDINGS.json"]),q=JSON.parse(f["QUERY_INVENTORY.json"]);
 const pinok=(b,p)=>{if(typeof b!=="string")return false;const x=H.fingerprint(b);return["bytes","sha256","git_blob_sha1"].every(k=>x[k]===p[k]);};
 for(const kind of ["runner","workflow"]){
  const ops=d[kind+"_operations"],current=kind==="runner"?r:w,old=B[kind==="runner"?"HOSTED_RUNNER.py":"HOSTED_WORKFLOW.yml.txt"];let fw=old,rv=current;
  for(const op of ops){add(kind+"-forward-"+op.id,fw.split(op.before).length-1===op.count);fw=fw.split(op.before).join(op.after);}
  for(const op of [...ops].reverse()){add(kind+"-inverse-"+op.id,rv.split(op.after).length-1===op.count);rv=rv.split(op.after).join(op.before);}
  add(kind+"-whole-narrow-inverse",fw===current&&rv===old);
  for(const op of [...JSON.parse(B["EXACT_CONTROLLER_DELTA.json"])[kind+"_operations"]].reverse()){if(rv.split(op.after).length-1!==op.count)throw Error("actual chain anchor "+op.id);rv=rv.split(op.after).join(op.before);}
  add(kind+"-whole-actual228-inverse",rv===B["reference/baseline228r1/"+(kind==="runner"?"HOSTED_RUNNER.py":"HOSTED_WORKFLOW.yml.txt")]);
 }
 add("six-runner-five-workflow",d.runner_operations.length===6&&d.workflow_operations.length===5);
 for(const span of d.protected_native_engine_and_helpers){const cut=s=>s.slice(s.indexOf(span.start_anchor),s.indexOf(span.end_anchor,s.indexOf(span.start_anchor)+span.start_anchor.length));add("protected-"+span.name,cut(r)===cut(B["reference/baseline228r1/HOSTED_RUNNER.py"])&&pinok(cut(r),span.pin));}
 const bs=d.protected_bootstrap_fetch,cutw=s=>s.slice(s.indexOf(bs.start_anchor),s.indexOf(bs.end_anchor,s.indexOf(bs.start_anchor)+bs.start_anchor.length));add("protected-transport02-fetch",cutw(w)===cutw(B["reference/baseline228r1/HOSTED_WORKFLOW.yml.txt"])&&pinok(cutw(w),bs.pin));
 for(const[name,path]of Object.entries(i.pin_paths))add("input-pin-"+name,pinok(f[path],i.pins[name]));
 const target=JSON.parse(r.slice(r.indexOf("TARGETS = ")+10,r.indexOf("\nSTANDARD_PINS"))),t=target[0];
 add("one-current232-target",target.length===1&&t.module==="OneEightLow111SmallSevenLowerFour"&&same(target,i.ordered_targets));
 for(const kind of ["source","audit"]){
  const body=f[i.pin_paths[kind==="source"?"source":"full_literal_audit"]],commands=body.split("\n").map(l=>l.trim()).filter(l=>/^#(?:check|print axioms)\b/.test(l)),imports=body.split("\n").filter(l=>l.startsWith("import ")).flatMap(l=>l.slice(7).trim().split(/\s+/));
  add(kind+"-unchanged-whole-authority",body===C[kind]);
  add(kind+"-byte-SHA-Git-pins",same([H.fingerprint(body).bytes,H.fingerprint(body).sha256],t[kind+"_pin"])&&H.fingerprint(body).git_blob_sha1===t[kind+"_git_sha1"]);
  add(kind+"-four-command-order",commands.length===4&&same(commands,t[kind+"_commands"])&&same(commands,q[kind+"_commands"]));
  const ns="P196.Research.OneEightLow111SmallSevenLowerFour"+(kind==="audit"?"Audit":"");const queries=commands.map(c=>c.startsWith("#check ")?["check",ns+"."+c.slice(7)]:["axioms",ns+"."+c.slice(14)]);
  add(kind+"-full-qualified-query-order",same(queries,t[kind+"_queries"])&&same(queries,q[kind+"_queries"]));
  add(kind+"-complete-imports",same(imports,t[kind+"_imports"]));
 }
 add("full18-17-two-literals-eight-outputs",same(q.public_arities,[18,17])&&same(q.full_literal_arities,[18,17])&&q.literal_declarations===2&&q.ordered_outputs===8&&t.literal_declarations===2&&i.source_scope.total_outputs===8);
 const peer=JSON.parse(f["reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"]);
 add("genuine135-18-source-peer",peer.outcome.current_independent_comparisons===135&&peer.outcome.manual_proof_interface_assessments===18&&peer.candidate.source.git_blob_sha1===t.source_git_sha1&&peer.candidate.full_audit.git_blob_sha1===t.audit_git_sha1&&t.source_review_blob===H.fingerprint(f["reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"]).git_blob_sha1);
 add("genuine-source-publication",i.reused_source_peer.publication==="0aa3d86c692196d157fa67c3674d9934c50cd974");
 const late=JSON.parse(f["reference/derivation231/INDEPENDENT_CURRENT_CONTROL_REVIEW.json"]);
 add("late231-actual509-16-peer",late.current_independent_comparisons===509&&late.manual_assessments===16&&pinok(B["HOSTED_RUNNER.py"],late.approved_runner)&&pinok(B["HOSTED_WORKFLOW.yml.txt"],late.approved_workflow));
 return {schema:"p196-sole232-current-author-data-A-v1",comparisons:rows.length,failed:rows.filter(x=>!x.pass),rows};
}
return {verify232A};