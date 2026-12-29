function review229r1B(){
const parse=eval("("+load("root516_python_data_literal_parser_code")+")"),f=load("root229r1_controller_files"),base=load("root229_controller_files"),d=load("root229r1_control_descriptor"),fps=load("root229r1_candidate_fingerprints"),checks=load("root229r1_root_current_control_checks");
const ck=(name,pass)=>{checks.push({name,pass:!!pass});store("root229r1_root_current_control_checks",checks);},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),eq=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob_sha1===b.git_blob_sha1;
const dx=JSON.parse(f["EXACT_CONTROLLER_DELTA.json"]);
for(const z of dx.metadata.documents){
 const before=JSON.parse(f[z.before_path]),after=JSON.parse(f[z.after_path]),x=JSON.parse(f[z.before_path]);let ok=eq(fps[z.before_path],z.before_pin)&&eq(fps[z.after_path],z.after_pin);
 for(const op of z.operations){const has=Object.hasOwn(x,op.key);if(op.kind==="add"){ok=ok&&!has;x[op.key]=op.after;}else if(op.kind==="replace"){ok=ok&&has&&same(x[op.key],op.before);x[op.key]=op.after;}else if(op.kind==="remove"||op.kind==="delete"){ok=ok&&has&&same(x[op.key],op.before);delete x[op.key];}else throw Error("Unknown metadata operation");}
 ok=ok&&same(Object.fromEntries(z.after_key_order.map(k=>[k,x[k]])),after);const y=JSON.parse(f[z.after_path]);
 for(const op of [...z.operations].reverse()){if(op.kind==="add"){ok=ok&&same(y[op.key],op.after);delete y[op.key];}else if(op.kind==="replace"){ok=ok&&same(y[op.key],op.after);y[op.key]=op.before;}else y[op.key]=op.before;}
 ck("whole forward inverse metadata:"+z.id,ok&&same(Object.fromEntries(z.before_key_order.map(k=>[k,y[k]])),before));
}
ck("8 metadata documents79 operations",dx.metadata.documents.length===8&&dx.metadata.documents.reduce((n,z)=>n+z.operations.length,0)===79);
const extract=raw=>parse(raw.match(/\nTARGETS = ([\s\S]*?)\nSTANDARD_PINS =/)[1].trim()),ts=extract(f["HOSTED_RUNNER.py"]),t=ts[0],ot=extract(base["HOSTED_RUNNER.py"])[0];store("root229r1_exact_target_specs",ts);
const q=JSON.parse(f["QUERY_INVENTORY.json"]),inp=JSON.parse(f["INPUT_BINDINGS.json"]),a=JSON.parse(f["ACTIVATION.TEMPLATE.json"]),g=JSON.parse(f["SOURCE_IMPORT_CLOSURE.json"]),m=JSON.parse(f["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),bm=JSON.parse(base["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]);
ck("sole unchanged module",ts.length===1&&t.module===ot.module&&t.module==="OneEightLow111MatchedEightSecondSuccessor");
for(const k of ["source_imports","audit_imports","source_commands","source_queries","audit_commands","audit_queries","literal_declarations","audit_pin","audit_git_sha1"])ck("unchanged target contract:"+k,same(t[k],ot[k]));
ck("whole query inventory unchanged",f["QUERY_INVENTORY.json"]===base["QUERY_INVENTORY.json"]);
ck("public/full17/18 eight outputs",same(q.public_arities,[17,18])&&same(q.full_literal_arities,[17,18])&&q.full_literal_declarations===2&&q.total_required_outputs===8);
ck("exact reviewed repaired source",f[d.operative.source.path]===load("root229r1_source_raw")&&t.source_git_sha1==="8693203476e2f9b2812f24b63c9ad54c61f0a85b"&&same(t.source_pin,[11918,"84c5a46801aab21803e5e96ab5ea6be35da4c3ab57922290daea370684dc903a"]));
ck("exact unchanged full audit",f[d.operative.audit.path]===load("root229r1_audit_raw")&&t.audit_git_sha1==="74b091ab184ed581766c3ac3e84031f0934148a6");
ck("genuine52/9 source repair peer exact",f["reference/source_repair_peer/INDEPENDENT_SOURCE_DELTA_REVIEW.json"]===load("root229r1_current_source_review_raw"));
ck("genuine original301 control authority exact",f[inp.pin_paths.original229_genuine_control_review]===load("root229_current_control_review_raw"));
for(const [kind,path]of [["source",d.operative.source.path],["audit",d.operative.audit.path]])ck(kind+" actual complete queries",same(f[path].split("\n").filter(x=>/^#(?:check|print axioms) /.test(x)),q[kind+"_commands"]));
ck("52 identities whole unchanged",f["ACCEPTED_OBJECT_IDENTITIES_52.json"]===base["ACCEPTED_OBJECT_IDENTITIES_52.json"]);
ck("36 whole object rows unchanged",same(m.objects,bm.objects));
ck("36 accepted import rows unchanged",same(m.accepted_imports,bm.accepted_imports));
const objs=Array.isArray(m.objects)?m.objects:Object.values(m.objects);
ck("36providers72parts81937768bytes",objs.length===36&&objs.reduce((n,o)=>n+o.parts.length,0)===72&&objs.reduce((n,o)=>n+o.expected_object.bytes,0)===81937768);
ck("all count joins52/36/36/36/36/36",same(Object.values(inp.count_joins),[52,36,36,36,36,36]));
ck("sole admitted228 import and no failed source provider",same(g.direct_imports,["OneEightLow111SmallSurvivorSuccessor"])&&!g.topological_order.includes(t.module));
const seen=new Set(),ordered=new Set();let top=true;for(const mod of g.topological_order){for(const dep of g.accepted_imports[mod]??[])if(dep!=="Std"&&!ordered.has(dep))top=false;ordered.add(mod);}const visit=x=>{if(x==="Std"||seen.has(x))return;seen.add(x);for(const y of g.accepted_imports[x]??[])visit(y);};g.direct_imports.forEach(visit);
ck("same minimal36 topological closure",top&&seen.size===36&&g.topological_order.length===36&&g.topological_order.every(x=>seen.has(x)));
ck("current disabled authority null",a.enabled===false&&a.task===null&&a.approved_task_id===null&&a.current_control_review_pin===null&&Object.values(inp.authority).every(v=>v===null));
ck("actual797 fresh identity required",a.required_actual_actor.owner==="bowen"&&a.required_actual_actor.agentNumber===797&&a.required_actual_actor.fence===null);
ck("same600s8GiB1CPU",same(inp.resources,JSON.parse(base["INPUT_BINDINGS.json"]).resources)&&inp.resources.wall_seconds===600&&inp.resources.memory_bytes===8589934592&&inp.resources.cpu_count===1);
ck("owned branch activation-only workflow",f["HOSTED_WORKFLOW.yml.txt"].includes("branches:\n      - p196-custody/f86-v163-recovery\n    paths:\n      - "+inp.proposed_root+"/ACTIVATION.json"));
ck("no workflowwrite14/13bounds",f["HOSTED_WORKFLOW.yml.txt"].includes("permissions: {}")&&f["HOSTED_WORKFLOW.yml.txt"].includes("timeout-minutes: 14")&&f["HOSTED_WORKFLOW.yml.txt"].includes("timeout-minutes: 13"));
ck("original229 full receipt required before activation",a.required_original229_complete_receipt_and_charge_before_activation===true);
ck("original229 recovery now fulfilled",load("root229_failure_publication_published")?.commit==="735a2680785b2bb2b6cb4ec6cf99fcffbcc3580e"&&load("root229_root_failed_native_intake")?.checks.every(x=>x.pass)&&load("root229_charge_counted_once")===true&&load("root229_unique_run_cost").actual_whole_wrapper_seconds==="198.223804396");
ck("original229 failed task closed19049",load("root229_native_task_finish").task.status==="failed"&&load("root229_native_task_finish").task.resultEventId===19049);
ck("repair not yet admitted",!load("root229r1_component_admission_published"));
ck("unknown total retained",a.prior_accounting.all_column50_seconds===null&&JSON.stringify(a.prior_accounting).includes("INTERRUPTED_UNKNOWN")&&JSON.stringify(a.prior_accounting).includes("UNQUANTIFIED"));
store("root229r1_root_review_inputs",{inputs:inp,activation:a,target:t,query:q});return{checks:checks.length,failed:checks.filter(x=>!x.pass),targetFieldsChanged:Object.keys(t).filter(k=>!same(t[k],ot[k]))};
}