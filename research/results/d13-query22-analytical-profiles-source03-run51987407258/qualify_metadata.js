function verifySource03Metadata(){
const K="analytical23_source03_intake:",get=p=>load(K+"REPORT:"+p),id=p=>load(K+"REPORT:"+p+"_identity"),raw=p=>load(K+"REPORT:"+p+"_text");
const m=get("strict-object-verification.json"),rm=get("receipt_manifest.json"),pub=get("accepted-objects/manifest.json"),caller=get("source_pins.json"),base=load(K+"CONTEXT342"),rt=load("analytical23_source03:RUNTIME_INDEX"),state=load(K+"STATE"),files=load(K+"REPORT_FILES");
const rows=[];function check(label,value){rows.push({check:label,pass:!!value});if(!value)throw Error(label);}
function canon(x){if(Array.isArray(x))return x.map(canon);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]));return x;}
const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
check("candidate exact",m.source_commit===state.candidate&&rm.source_commit===state.candidate&&pub.source_commit===state.candidate);
check("master branch",m.branch===state.branch);check("original attempt",rm.run_id===String(state.run_id)&&rm.run_attempt==="1");
check("failure retained",m.status==="failed"&&rm.status==="failed"&&pub.original_gate_status==="failed");
check("target order master",eq(m.target_order,rt.target_order));check("target order caller",eq(caller.target_order,rt.target_order));
check("completed prefix five",eq(m.completed_targets,rt.target_order.slice(0,5)));check("manifest completed prefix",eq(rm.completed_targets,m.completed_targets));
check("blocked suffix seventeen",eq(m.blocked_targets,rt.target_order.slice(6)));check("six target records",eq(Object.keys(m.targets).sort(),rt.target_order.slice(0,6).sort()));
check("five publication outputs",eq(Object.keys(pub.published).sort(),m.completed_targets.slice().sort()));check("publication selection full23",eq(pub.selected,rt.target_order));
check("failed plus blocked unpublished",eq(Object.keys(pub.not_published).sort(),rt.target_order.slice(5).sort()));
check("caller exact frozen",eq(id("source_pins.json"),{blob:rt.controls.caller.blob,sha256:rt.controls.caller.sha256,bytes:rt.controls.caller.bytes}));
check("master caller hash",m.manifest_sha256===id("source_pins.json").sha256);check("publication caller hash",pub.source_pins_sha256===m.manifest_sha256);
check("publication master hash",pub.original_master_sha256===id("strict-object-verification.json").sha256);check("receipt master hash",rm.sha256["strict-object-verification.json"]===pub.original_master_sha256);
check("copy-only dependency operations",m.dependency_compilation===false&&m.dependency_replays_repeated===false&&m.old_receipts_rebound===false&&m.graph_query_invocations===0);
check("compiler exact",m.compiler_sha256===caller.expected_compiler_sha256);check("checker exact",m.checker_sha256===caller.expected_checker_sha256&&m.checker_commit===caller.checker_source_commit);
check("one import root",m.single_complete_import_root===true&&m.LEAN_NUM_THREADS==="1");
check("context module count",Object.keys(base.modules).length===342&&base.module_count===342);check("context file count",Object.keys(base.files).length===864&&base.file_count===864);
check("master and caller342",Object.keys(m.modules).length===342&&Object.keys(caller.modules).length===342&&caller.verified_dependency_count===342);
for(const [name,x]of Object.entries(base.modules)){check("old caller module "+name,eq(caller.modules[name],x));check("old master module "+name,eq(m.modules[name],x));}
for(const [path,x]of Object.entries(base.files))check("old file "+path,eq(caller.files[path],x));
for(const name of rt.target_order){check("frozen target caller "+name,eq(caller.targets[name],rt.targets[name]));check("frozen target master "+name,eq(m.target_source_bindings[name],rt.targets[name]));check("new target absent from basis "+name,!base.modules[name]);}
check("staged files887",Object.keys(caller.files).length===887);check("closure156",m.target_reachable_project_dependency_count===156&&caller.target_reachable_project_dependency_count===156);
const done=new Set(Object.keys(base.modules));let audits=0;
function parseAxioms(text){const out={};const reg=/'([^']+)' (?:depends on axioms:\s*\[([\s\S]*?)\]|does not depend on any axioms)/g;let z;while((z=reg.exec(text)))out[z[1]]=z[2]?z[2].split(",").map(s=>s.trim()).filter(Boolean):[];return out;}
const qualified=[];
for(let i=0;i<5;i++){
 const name=rt.target_order[i],spec=rt.targets[name],t=get("target-"+i+".json"),po=pub.published[name],side=get("accepted-objects/objects/"+name+".json");
 check("target master equality "+i,eq(t,m.targets[name]));check("completed status "+i,t.status==="passed"&&t.stage==="complete");
 check("source sha "+i,t.source_sha256===spec.source_sha256&&po.source_sha256===spec.source_sha256);
 check("original paths "+i,t.source.endsWith("/payload/"+spec.source)&&t.object.endsWith("/payload/"+spec.object));
 check("source blob bytes "+i,id("accepted-objects/objects/"+name+".lean").blob===spec.source_blob&&id("accepted-objects/objects/"+name+".lean").bytes===spec.source_bytes);
 check("source content sha "+i,id("accepted-objects/objects/"+name+".lean").sha256===spec.source_sha256);
 const imports=raw("accepted-objects/objects/"+name+".lean").split(/\r?\n/).filter(s=>/^import\s+P196\./.test(s)).map(s=>s.trim().slice(7));
 check("source imports "+i,eq(imports,spec.imports));for(const imp of spec.imports)check("accepted import "+i+" "+imp,done.has(imp));
 check("endpoints "+i,eq(t.endpoints,spec.endpoints));audits+=t.endpoints.length;
 check("previous completed prefix "+i,eq(t.completed_predecessors,rt.target_order.slice(0,i)));
 check("predecessor object count "+i,Object.keys(t.predecessor_objects).length===i);
 for(let j=0;j<i;j++)check("predecessor object "+i+"/"+j,t.predecessor_objects[rt.target_order[j]]===m.targets[rt.target_order[j]].object_sha256);
 check("object preserved "+i,t.object_unchanged_after_replay===true&&t.source_unchanged===true&&t.object_unchanged===true&&t.strict_object_and_replayed_object_identical===true);
 check("sidecar exact "+i,eq(side,po));check("sidecar object "+i,po.object_sha256===t.object_sha256&&po.roundtrip_sha256===t.object_sha256&&po.object_bytes===po.roundtrip_bytes&&po.object_bytes>0&&po.object_bytes<=33554432);
 check("sidecar source "+i,po.source_bytes===spec.source_bytes&&po.source_sha256===spec.source_sha256&&po.original_source_path===t.source&&po.original_object_path===t.object);
 check("sidecar selector "+i,eq(po.selector,["targets",name])&&po.kind==="new_target_already_verified"&&po.module===name);
 check("axioms sidecar "+i,eq(po.axioms,t.axioms));check("axioms build equality "+i,eq(t.build_axioms,t.axioms));
 for(const [field,stem]of [["build","strict-build"],["replay","official-same-object-replay"],["endpoint_audit","audit-imported-endpoints"]]){
   const a=t[field],ap=stem+"-"+i+".json",lp=stem+"-"+i+".log";
   check("action raw equality "+i+"/"+field,eq(a,get(ap)));check("action success "+i+"/"+field,a.status==="passed"&&a.exit_code===0&&!a.wall_timeout);
   check("action limits "+i+"/"+field,a.cpu_limit_seconds===1200&&a.wall_limit_seconds===1210&&a.address_space_limit_bytes===8589934592&&a.LEAN_NUM_THREADS==="1");
   check("action log hash "+i+"/"+field,a.log_sha256===id(lp).sha256&&rm.sha256[lp]===id(lp).sha256);
   check("action record manifest "+i+"/"+field,rm.sha256[ap]===id(ap).sha256);
   check("action master record "+i+"/"+field,m.actions.filter(x=>x.name===a.name).length===1&&eq(m.actions.find(x=>x.name===a.name),a));
   check("action import root "+i+"/"+field,a.LEAN_PATH===m.LEAN_PATH);
 }
 check("strict warning-as-error "+i,t.build.command.includes("-DwarningAsError=true")&&t.build.command.includes("-o")&&t.build.command.includes(t.object)&&t.build.command.includes(t.source));
 check("replay exact module "+i,eq(t.replay.command,[m.checker,name]));
 check("audit imports "+i,raw("AuditTarget"+i+".lean")==="import "+name+"\n"+spec.endpoints.map(e=>"#print axioms "+e).join("\n")+"\n");
 check("audit original sha "+i,t.audit_source_sha256===id("AuditTarget"+i+".lean").sha256);
 const template=load(K+"AUDIT_TEMPLATE:"+i+"_text").trim().split(/\r?\n/).filter(Boolean).map(s=>s.replace(/^#print axioms /,""));
 check("audit template selectors "+i,eq(template,spec.endpoints));
 check("build axiom output "+i,eq(parseAxioms(raw("strict-build-"+i+".log")),t.build_axioms));
 check("imported axiom output "+i,eq(parseAxioms(raw("audit-imported-endpoints-"+i+".log")),t.axioms));
 check("audit all endpoints "+i,eq(Object.keys(t.axioms).sort(),spec.endpoints.slice().sort()));
 for(const ep of spec.endpoints)for(const ax of t.axioms[ep])check("standard axiom "+i+"/"+ep+"/"+ax,["propext","Classical.choice","Quot.sound"].includes(ax));
 check("no original errors "+i,!/\berror:|\bwarning:|\bsorryAx\b|\bunsafeCast\b/.test(raw("strict-build-"+i+".log")+raw("audit-imported-endpoints-"+i+".log")));
 for(const suffix of [".json",".lean",".olean.gz.b64"]){const path="accepted-objects/objects/"+name+suffix;const f=files.find(x=>x.path===path),pin=pub.files["objects/"+name+suffix];check("published path "+i+"/"+suffix,!!f&&!!pin&&f.size===pin.bytes);}
 const carrier=files.find(x=>x.path==="accepted-objects/"+po.encoded_object_file);
 check("carrier published metadata "+i,carrier.size===po.base64_bytes&&pub.files[po.encoded_object_file].sha256===po.base64_sha256&&pub.files[po.encoded_object_file].bytes===po.base64_bytes);
 qualified.push({index:i,module:name,target_record:id("target-"+i+".json"),source:{blob:spec.source_blob,sha256:spec.source_sha256,bytes:spec.source_bytes},object:{sha256:t.object_sha256,bytes:po.object_bytes},carrier:{path:state.expected_report_prefix+"/accepted-objects/"+po.encoded_object_file,blob:carrier.sha,sha256:po.base64_sha256,bytes:po.base64_bytes},sidecar:id("accepted-objects/objects/"+name+".json"),audits:t.endpoints.length});
 done.add(name);
}
check("eight audited endpoints",audits===8);
const fail=get("target-5.json");check("failed target full",eq(fail,m.targets[rt.target_order[5]])&&fail.status==="failed"&&fail.stage==="strict_compile");
check("failed target source",fail.source_sha256===rt.targets[rt.target_order[5]].source_sha256);check("failed strict result",fail.build.exit_code===1&&fail.build.status==="failed"&&!fail.build.wall_timeout);
check("failed strict preserved",eq(fail.build,get("strict-build-5.json"))&&fail.build.log_sha256===id("strict-build-5.log").sha256);
check("failed replay/audit absent",!fail.replay&&!fail.endpoint_audit&&!fail.object_sha256);
check("actions exact16",m.actions.length===16);
const g=get("EXECUTION_GUARD.json");check("original guard terminal one",g.status==="RETURNED_FAILURE"&&g.invocations===1&&g.run_id===String(state.run_id)&&g.run_attempt==="1"&&g.source_commit===state.candidate);
check("original guard master sha",g.receipt_sha256===id("strict-object-verification.json").sha256&&g.manifest_sha256===m.manifest_sha256);
const recovery=get("accepted342-recovery.json");check("copy-only recovery",recovery.dependency_compilations===0&&recovery.dependency_replays===0&&recovery.original_receipts_not_rebound===true);
return{schema:"p196-analytical23-source03-original-metadata-qualification.v1",status:"PASS_GENUINE_FIVE_TARGET_PREFIX_BYTES_PENDING",run_id:state.run_id,job_id:state.job_id,run_attempt:1,source_commit:state.candidate,receipt_commit:"26588234ce19dc7aa32d50b8ad9eaaa3aed56ad6",input_context:state.input_context,master:id("strict-object-verification.json"),source_pins:id("source_pins.json"),publication_manifest:id("accepted-objects/manifest.json"),receipt_manifest:id("receipt_manifest.json"),original_job_log:state.log.raw_identity||load(K+"ORIGINAL_JOB_LOG_identity"),qualified,failed_target:rt.target_order[5],failed_record:id("target-5.json"),strict_failure_log:id("strict-build-5.log"),blocked_targets:m.blocked_targets,total_checks:rows.length,checks:rows,original_object_io:0,proof_calls:0};
}