function validateAnalytical8Original(load,p){
 const rows=load(p+"ORIGINAL_TREE_ROWS"),row=n=>rows.find(x=>x.relative===n),raw=n=>load(p+"META:"+row(n).blob),identity=n=>load(p+"META:"+row(n).blob+"_identity");
 const plan=load(p+"PLAN"),caller=load(p+"CALLER"),basis=load(p+"BASIS"),master=raw("strict-object-verification.json"),manifest=raw("receipt_manifest.json"),publication=raw("accepted-objects/manifest.json"),run=load(p+"RUN03"),jobs=load(p+"JOBS03").jobs,checks=[];
 const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x,eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 function ck(label,value){checks.push({label,pass:!!value});if(!value)throw Object.assign(Error(label),{checks});}
 ck("exact authenticated run",run.id===plan.run_id&&run.run_attempt===1&&run.head_sha===plan.candidate&&run.head_branch===plan.branch&&run.path===plan.workflow_path&&run.event==="push");
 ck("run terminal success",run.status==="completed"&&run.conclusion==="success");
 ck("sole authenticated terminal job",jobs.length===1&&jobs[0].id===plan.job_id&&jobs[0].run_id===plan.run_id&&jobs[0].status==="completed"&&jobs[0].conclusion==="success");
 ck("receipt sole exact source parent",load(p+"RECEIPT_COMMIT").parents.length===1&&load(p+"RECEIPT_COMMIT").parents[0].sha===plan.candidate);
 ck("original master source/branch/lane",master.source_commit===plan.candidate&&master.branch===plan.branch&&master.lane==="chain");
 ck("receipt run/source/attempt",manifest.source_commit===plan.candidate&&Number(manifest.run_id)===plan.run_id&&Number(manifest.run_attempt)===1&&manifest.lane==="chain");
 ck("master and receipt passed",master.status==="passed"&&manifest.status==="passed");
 ck("exact caller alias",row("source_pins.json").blob===load(p+"CALLER_identity").blob&&master.manifest_sha256===load(p+"CALLER_identity").sha256);
 ck("target order exact frozen plan",eq(master.target_order,plan.targets.map(x=>x.module))&&eq(master.target_order,caller.target_order));
 ck("all eight completed",eq(master.completed_targets,master.target_order)&&eq(manifest.completed_targets,master.target_order)&&Object.keys(master.targets).length===8);
 ck("complete frozen source bindings",eq(master.target_source_bindings,caller.targets));
 ck("old module count357",Object.keys(basis.modules).length===357&&Object.keys(master.modules).length===357);
 ck("old file count894",Object.keys(basis.files).length===894);
 for(const [n,v]of Object.entries(basis.modules))ck("preserved old module "+n,eq(master.modules[n],v)&&eq(caller.modules[n],v));
 for(const [n,v]of Object.entries(basis.files))ck("preserved old file "+n,eq(caller.files[n],v));
 ck("no dependency recompile/replay",master.dependency_compilation===false&&master.dependency_replays_repeated===false&&caller.dependency_compilation_permitted===false&&caller.dependency_replay_repeated===false);
 ck("input bytes unchanged",master.all_input_bytes_unchanged===true&&master.strict_objects_and_replayed_objects_identical===true);
 ck("compiler/checker identity",master.compiler_sha256===caller.expected_compiler_sha256&&master.checker_sha256===caller.expected_checker_sha256&&master.checker_commit===caller.checker_source_commit);
 const pf=raw("preflight.json"),guard=raw("EXECUTION_GUARD.json");
 ck("preflight exact357/902/171",pf.status==="passed"&&pf.verified_dependency_count===357&&pf.input_files===902&&pf.initial_reachable===171&&eq(pf.target_order,master.target_order));
 ck("original one-call guard",guard.status==="RETURNED_PASS"&&guard.invocations===1&&guard.source_commit===plan.candidate&&Number(guard.run_id)===plan.run_id&&Number(guard.run_attempt)===1&&guard.receipt_sha256===identity("strict-object-verification.json").sha256);
 ck("publication master/caller/source",publication.original_master_sha256===identity("strict-object-verification.json").sha256&&publication.source_pins_sha256===load(p+"CALLER_identity").sha256&&publication.source_commit===plan.candidate);
 ck("publication no proof/extra credit",publication.raw_receipts_preserved===true&&publication.compiler_or_replay_invoked===false&&publication.new_mathematical_credit===false);
 ck("exact selected publication",eq(Object.keys(publication.published).sort(),master.target_order.slice().sort())&&Object.keys(publication.not_published).length===0);
 for(const [name,sha]of Object.entries(manifest.sha256))ck("manifest raw SHA "+name,identity(name)?.sha256===sha);
 for(const r of rows.filter(x=>!x.relative.endsWith(".olean.gz.b64")))ck("original raw identity "+r.relative,identity(r.relative)?.blob===r.blob&&identity(r.relative)?.bytes===r.bytes);
 for(const [name,pin]of Object.entries(publication.files)){const r=row("accepted-objects/"+name);ck("publication actual leaf "+name,!!r&&r.bytes===pin.bytes);if(!name.endsWith(".olean.gz.b64"))ck("publication raw file "+name,identity("accepted-objects/"+name)?.sha256===pin.sha256);}
 const allowed=new Set(["propext","Classical.choice","Quot.sound"]);
 for(let i=0;i<8;i++){
  const spec=plan.targets[i],n=spec.module,t=master.targets[n],c=caller.targets[n],pub=publication.published[n];
  ck(n+": target exact raw",eq(raw("target-"+i+".json"),t));
  ck(n+": completed strict object",t.status==="passed"&&t.stage==="complete"&&t.module===n);
  ck(n+": exact source identity",t.source_sha256===spec.source.sha256&&c.source_blob===spec.source.blob&&c.source_bytes===spec.source.bytes&&pub.source_sha256===spec.source.sha256&&pub.source_bytes===spec.source.bytes);
  ck(n+": original source alias",row("accepted-objects/"+pub.source_file).blob===spec.source.blob);
  ck(n+": exact endpoints",eq(t.endpoints,spec.endpoints)&&eq(c.endpoints,spec.endpoints));
  ck(n+": predecessor map",eq(t.completed_predecessors,master.target_order.slice(0,i))&&eq(t.predecessor_objects,Object.fromEntries(master.target_order.slice(0,i).map(x=>[x,master.targets[x].object_sha256]))));
  for(const k of["source_unchanged","object_unchanged","object_unchanged_after_replay","strict_object_and_replayed_object_identical"])ck(n+": "+k,t[k]===true);
  ck(n+": same build/imported axioms",eq(t.axioms,t.build_axioms)&&eq(pub.axioms,t.axioms)&&eq(Object.keys(t.axioms).sort(),spec.endpoints.slice().sort()));
  for(const ep of spec.endpoints)ck(n+": allowed axioms "+ep,Array.isArray(t.axioms[ep])&&t.axioms[ep].every(x=>allowed.has(x)));
  const auditText=load(p+"META:"+row("AuditTarget"+i+".lean").blob+"_text"),printed=[...auditText.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1].trim());
  ck(n+": imported audit selectors",eq(printed,spec.endpoints)&&auditText.includes("import "+n)&&identity("AuditTarget"+i+".lean").sha256===t.audit_source_sha256);
  for(const [key,stem]of[["build","strict-build"],["replay","official-same-object-replay"],["endpoint_audit","audit-imported-endpoints"]]){
   const a=t[key];ck(n+": "+key+"0/0/0",a.status==="passed"&&a.exit_code===0&&a.wall_timeout===false);
   ck(n+": "+key+" exact original action",eq(raw(stem+"-"+i+".json"),a)&&master.actions.some(x=>eq(x,a)));
   ck(n+": "+key+" exact log",identity(stem+"-"+i+".log").sha256===a.log_sha256);
   ck(n+": "+key+" exact limits",a.cpu_limit_seconds===1200&&a.wall_limit_seconds===1210&&a.address_space_limit_bytes===8589934592&&a.LEAN_NUM_THREADS==="1"&&a.cpu_affinity.length===1);
   if(key!=="replay")ck(n+": "+key+" strict flags",a.command.includes("-j1")&&a.command.includes("-DwarningAsError=true"));
  }
  ck(n+": object identity/map",pub.module===n&&pub.object_sha256===t.object_sha256&&pub.roundtrip_sha256===t.object_sha256&&pub.object_bytes===pub.roundtrip_bytes&&pub.object_bytes>0&&pub.object_bytes<=33554432);
  ck(n+": compressed encoding",pub.encoding==="gzip-mtime0-base64-lines"&&pub.compression_level===9&&pub.gzip_bytes>0&&row("accepted-objects/"+pub.encoded_object_file).bytes===pub.base64_bytes);
  ck(n+": exact sidecar",eq(raw("accepted-objects/objects/"+n+".json"),pub));
 }
 return{schema:"p196.original-analytical8-right-one-source02.metadata-validation.v1",status:"PASS",checks,check_count:checks.length,source_commit:plan.candidate,receipt_commit:load(p+"RECEIPT"),run_id:plan.run_id,job_id:plan.job_id,master:identity("strict-object-verification.json"),caller:load(p+"CALLER_identity"),basis:load(p+"BASIS_identity"),accepted_targets:master.target_order,accepted_endpoint_audits:20,object_bytes_pending:true,old_objects_acquired:0,proof_calls:0};
}