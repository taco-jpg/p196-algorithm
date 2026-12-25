
const u=(new Function("tools","load","store",load("transport2:utils")))(tools,load,store);
const cfg=load("transport2:intake_config"),m=load("transport2:json:strict-object-verification.json"),p=load("transport2:json:source_pins.json"),ctx=load("transport2:accepted_context588"),pub=load("transport2:publication_manifest"),receipt=load("transport2:json:receipt_manifest.json");
const checks=[];const check=(name,ok,details)=>{checks.push({name,pass:!!ok,...(details===undefined?{}:{details})});if(!ok)throw Error(name);};
const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
const raw=rel=>load("transport2:raw:original:"+rel), pin=rel=>load("transport2:pin:original:"+rel);
const order=["P196.UniformSixRelaxationProbe.OriginalSavedSixInheritedCutWitness","P196.UniformSixRelaxationProbe.First228OriginalSavedSixInterior"];
check("master_passed",m.status==="passed");
check("source_commit",m.source_commit===cfg.source_commit);
check("branch",m.branch===cfg.branch);
check("three_target_order_bindings",eq(m.target_order,order)&&eq(p.target_order,order)&&eq(m.completed_targets,order)&&eq(pub.selected,order));
check("native_guard_once",JSON.parse(raw("EXECUTION_GUARD.json")).invocations===1&&JSON.parse(raw("EXECUTION_GUARD.json")).status==="RETURNED_PASS");
check("receipt_source_run_attempt",receipt.source_commit===cfg.source_commit&&+receipt.run_id===cfg.run_id&&+receipt.run_attempt===1&&receipt.status==="passed");
check("original_receipt_parent",load("transport2:receipt_commit").parents?.some(x=>x.sha===cfg.source_commit));
check("no_dependency_proof_or_graph_calls",m.dependency_compilation===false&&m.dependency_replays_repeated===false&&m.old_receipts_rebound===false&&m.graph_query_invocations===0);
check("all_input_bytes_unchanged",m.all_input_bytes_unchanged===true&&m.strict_objects_and_replayed_objects_identical===true);
check("runtime_exact",m.compiler_sha256===ctx.runtime.compiler_sha256&&m.checker_sha256===ctx.runtime.checker_sha256&&m.checker_commit===ctx.runtime.checker_commit);
check("original588_module_count",Object.keys(ctx.modules).length===588&&Object.keys(p.modules).length===588&&Object.keys(m.modules).length===588);
for(const [mod,row] of Object.entries(ctx.modules)){check("old_module_pin:"+mod,eq(p.modules[mod],row));check("old_module_master:"+mod,eq(m.modules[mod],row));}
check("old1356_file_count",Object.keys(ctx.files).length===1356);
for(const [path,row] of Object.entries(ctx.files))check("old_file:"+path,eq(p.files[path],row));
check("exact_two_new_source_inputs",Object.keys(p.files).length===1358);
const allPins=[...load("transport2:main_original_pins"),...load("transport2:publication_original_pins")];
check("54_original_records",allPins.length===54&&new Set(allPins.map(x=>x.path)).size===54);
for(const q of allPins){const h=u.hash(load("transport2:raw:"+q.key));check("original_record:"+q.path,h.sha256===q.sha256&&h.bytes===q.bytes);}
for(const [rel,sha] of Object.entries(receipt.sha256))check("receipt_digest:"+rel,pin(rel).sha256===sha);
check("publication_receipt_bindings",pub.source_commit===cfg.source_commit&&pub.source_pins_sha256===pin("source_pins.json").sha256&&pub.original_master_sha256===pin("strict-object-verification.json").sha256&&pub.original_gate_status==="passed");
check("publication_is_copy_only",pub.compiler_or_replay_invoked===false&&pub.raw_receipts_preserved===true&&pub.status==="BYTES_PRESERVED_FROM_EXPLICIT_ACCEPTED_RECEIPTS");
check("publication_manifest_digest_file",raw("accepted-objects/manifest.sha256").trim().split(/\s+/)[0]===pin("accepted-objects/manifest.json").sha256);
for(const [rel,f] of Object.entries(pub.files)){const q=pin("accepted-objects/"+rel);check("publication_file:"+rel,q.sha256===f.sha256&&q.bytes===f.bytes);}
for(const ev of pub.raw_evidence){const q=pin("accepted-objects/"+ev.file),rel=ev.original_path.split("/").pop();check("publication_evidence:"+ev.original_path,q.sha256===ev.sha256&&q.bytes===ev.bytes&&q.sha256===pin(rel).sha256);}
const readAxioms=log=>Object.fromEntries([...log.matchAll(/'([^']+)' depends on axioms:\s*\[([\s\S]*?)\]/g)].map(x=>[x[1],x[2].split(",").map(a=>a.trim()).filter(Boolean)]));
const results=[];
for(let i=0;i<order.length;i++){
 const mod=order[i],t=load("transport2:json:target-"+i+".json"),spec=p.targets[mod],side=JSON.parse(raw("accepted-objects/objects/"+mod+".json"));
 check("target_exact:"+mod,eq(t,m.targets[mod]));
 check("target_status:"+mod,t.module===mod&&t.status==="passed"&&t.stage==="complete");
 check("source_binding:"+mod,t.source_sha256===spec.source_sha256&&t.source.endsWith("/"+spec.source)&&spec.source_blob===pin("accepted-objects/"+side.source_file).blob);
 check("source_bytes:"+mod,side.source_sha256===spec.source_sha256&&side.source_bytes===spec.source_bytes&&pin("accepted-objects/"+side.source_file).sha256===spec.source_sha256);
 check("source_imports:"+mod,eq([...raw("accepted-objects/"+side.source_file).matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(x=>x[1]),spec.imports));
 check("target_endpoint_exact:"+mod,eq(t.endpoints,spec.endpoints)&&spec.endpoints.length===[4,5][i]);
 check("target_predecessors:"+mod,eq(t.completed_predecessors,order.slice(0,i)));
 for(const pred of order.slice(0,i))check("predecessor_object:"+mod+":"+pred,t.predecessor_objects[pred]===m.targets[pred].object_sha256);
 check("target_object_unchanged:"+mod,t.object_unchanged_after_replay===true&&t.source_unchanged===true&&t.object_unchanged===true&&t.strict_object_and_replayed_object_identical===true);
 check("publication_target_metadata:"+mod,eq(side,pub.published[mod])&&side.module===mod&&side.kind==="new_target_already_verified"&&eq(side.selector,["targets",mod]));
 check("published_same_object:"+mod,side.object_sha256===t.object_sha256&&side.roundtrip_sha256===t.object_sha256&&side.roundtrip_bytes===side.object_bytes&&side.original_object_path===t.object&&side.original_source_path===t.source);
 check("encoded_original_hash:"+mod,pin("accepted-objects/"+side.encoded_object_file).sha256===side.base64_sha256&&pin("accepted-objects/"+side.encoded_object_file).bytes===side.base64_bytes);
 check("bounded_original_object:"+mod,side.object_bytes>0&&side.object_bytes<=33554432&&side.gzip_bytes>0&&side.gzip_bytes<=33554432);
 for(const [field,stem] of [["build","strict-build-"],["replay","official-same-object-replay-"],["endpoint_audit","audit-imported-endpoints-"]]){
  const a=t[field],r=JSON.parse(raw(stem+i+".json"));
  check("action_record:"+mod+":"+field,eq(a,r)&&eq(a,m.actions.find(x=>x.name===stem+i)));
  check("action_pass:"+mod+":"+field,a.status==="passed"&&a.exit_code===0&&a.wall_timeout===false);
  check("action_limits:"+mod+":"+field,a.cpu_limit_seconds===1200&&a.wall_limit_seconds===1210&&a.address_space_limit_bytes===8589934592&&a.LEAN_NUM_THREADS==="1"&&eq(a.cpu_affinity,[0]));
  check("action_log:"+mod+":"+field,a.log_sha256===pin(stem+i+".log").sha256&&a.log.endsWith("/"+stem+i+".log"));
  check("action_import_root:"+mod+":"+field,a.LEAN_PATH===m.LEAN_PATH&&a.cwd.endsWith("/payload/sources"));
 }
 check("strict_command:"+mod,t.build.command.includes("-DwarningAsError=true")&&t.build.command.includes("-j1")&&t.build.command.includes(t.object)&&t.build.command.includes(t.source));
 check("replay_module:"+mod,t.replay.command.length===2&&t.replay.command[1]===mod&&t.replay.command[0]===m.checker);
 check("audit_source_hash:"+mod,t.audit_source_sha256===pin("AuditTarget"+i+".lean").sha256);
 check("audit_source_import:"+mod,raw("AuditTarget"+i+".lean").split("\n")[0]==="import "+mod);
 check("audit_source_endpoints:"+mod,eq([...raw("AuditTarget"+i+".lean").matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),spec.endpoints));
 const printBuild=readAxioms(raw("strict-build-"+i+".log")),printAudit=readAxioms(raw("audit-imported-endpoints-"+i+".log"));
 check("axioms_build_target:"+mod,eq(printBuild,t.build_axioms));
 check("axioms_audit_target:"+mod,eq(printAudit,t.axioms));
 check("axioms_exact_across_stages:"+mod,eq(t.build_axioms,t.axioms)&&eq(t.axioms,side.axioms)&&eq(Object.keys(printAudit),spec.endpoints));
 check("axioms_allowed:"+mod,Object.values(t.axioms).flat().every(x=>["propext","Classical.choice","Quot.sound"].includes(x)));
 check("no_sorry_or_error:"+mod,!/sorryAx|\berror:|declaration uses 'sorry'/.test(raw("strict-build-"+i+".log")+raw("audit-imported-endpoints-"+i+".log")));
 results.push({module:mod,source:spec,object_sha256:t.object_sha256,object_bytes:side.object_bytes,axioms:t.axioms,metadata:side,stage_exits:[t.build.exit_code,t.replay.exit_code,t.endpoint_audit.exit_code]});
}
const review={schema:"p196.original-native-raw-intake-review.v1",status:"ORIGINAL_RAW_RECEIPTS_PASS_BYTE_INTAKE_PENDING",original:cfg,check_count:checks.length,checks,targets:results,accepted_basis:{modules:588,files:1356,context:load("transport2:pin:accepted_context588")},original_records:allPins,operations:{original_new_object_decodes:0,old_object_decodes:0,proof_calls:0,query_calls:0},scope:m.scope};
store("transport2:raw_review",review);return review;
