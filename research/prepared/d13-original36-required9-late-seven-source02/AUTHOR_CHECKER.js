function checkRequired9Programs(){
const checks=[], C=(id,pass)=>checks.push({id,pass:!!pass}), eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const h=new Function(load("stream_identity_text")+";return streamTextIdentity;")(),p=load("r9:programs"),m=load("r9:metadata_result").results,b=load("r9:binding"),cfg=load("r9:config"),old=load("r9:base_runtime"),group=load("r9:prefix1_group_object"),entry=b.entry.record,order=cfg.target_order,current=m.TARGET_SPEC.object.targets;
C("Root actual admission",load("r9:admission_object").status==="ROOT_ADMITTED_VERIFIED_PREFIX1_ONLY");
C("fixed440 distinct global450",b.selected.blob==="0bee0018f997afd4f882f75e86afb3ab1cc066d7"&&b.global_authority.selected_count===450&&b.global_authority.canonical_count===447);
C("exact native receipt parent",b.parent==="d9bde28bf13fee31a46474a56b7653a238136cf5"&&b.parent_tree==="245a761a6730a785dee504fb3be29651275a14e5");
C("original custody closed",eq(b.closed_attempt.closed_original_counts,{log:1,carrier:1,decode:1}));
C("exact unfinished suffix",eq(order,old.target_order.slice(1))&&order.length===9);
C("exact order SHA",h(JSON.stringify(order)).digest===cfg.target_order_sha256);
C("11 unchanged audit selectors",order.reduce((s,n)=>s+current[n].endpoints.length,0)===11);
C("Early copy only",!order.includes(b.entry.module)&&entry.new_compilation===false);
C("Early source literal",entry.source_sha256===old.targets[b.entry.module].source_sha256&&entry.source_bytes===old.targets[b.entry.module].source_bytes);
C("Early object actual",entry.object_sha256==="a28e052d98f22e1d654a837c17931c7e174a2f45d0ca700baa6a6adee25bf8bd"&&entry.object_bytes===1355152);
for(const[n,v]of Object.entries(p)){
 C(n+" complete identity",h(v.text).digest===v.current.sha256&&h(v.text).bytes===v.current.bytes&&h(v.text,"sha1",true).digest===v.current.blob);
 C(n+" current fresh path",v.current.path.startsWith(cfg.package+"/"));
 C(n+" exact region inverse retained",v.delta.forward_inverse_once&&v.delta.regions.every(x=>x.old.length>0));
}
C("eight programs",Object.keys(p).length===8);
C("74 exact regions",Object.values(p).reduce((n,x)=>n+x.delta.regions.length,0)===74);
for(const[n,v]of Object.entries(m)){
 C(n+" complete identity",h(v.text).digest===v.current.sha256&&h(v.text,"sha1",true).digest===v.current.blob);
 C(n+" exact metadata inverse retained",load("r9:metadata_deltas")[n].forward_inverse_once);
}
for(const n of order){
 C(n+" audit/import contract",eq(current[n].endpoints,old.targets[n].endpoints)&&eq(current[n].imports,old.targets[n].imports)&&current[n].audit_namespace===old.targets[n].audit_namespace&&current[n].audit_sha256===old.targets[n].audit_sha256);
 C(n+" exact source pin",n===order[0]?current[n].source_blob===cfg.source_repair.blob&&current[n].source_sha256===cfg.source_repair.sha256&&current[n].source_bytes===cfg.source_repair.bytes:current[n].source_blob===old.targets[n].source_blob&&current[n].source_sha256===old.targets[n].source_sha256&&current[n].source_bytes===old.targets[n].source_bytes);
}
const closure=m.IMPORT_CLOSURE.object,oldClosure=load("r9:base_obj:IMPORT_CLOSURE");
C("literal428 import edges",eq(closure.edges,oldClosure.edges)&&closure.edges.length===428);
C("literal13 toolchain roots",eq(closure.toolchain_roots,oldClosure.toolchain_roots)&&closure.toolchain_roots.length===13);
C("245 accepted keys",closure.accepted_project_dependencies.length===245&&new Set(closure.accepted_project_dependencies).size===245&&eq(closure.accepted_project_dependencies,oldClosure.accepted_project_dependencies.concat(b.entry.module).sort()));
C("one pending source changed",m.SOURCE_RECORDS.object.source_changes===1&&m.SOURCE_RECORDS.object.audit_changes===0);
const files=m.STAGED_FILES.object.files,oldFiles=load("r9:base_obj:STAGED_FILES").files;
C("1069 staged files",Object.keys(files).length===1069&&m.STAGED_FILES.object.accepted_files===1060&&m.STAGED_FILES.object.new_source_files===9);
C("Early object sole new file",eq(Object.keys(files).filter(k=>!(k in oldFiles)),[entry.object])&&Object.keys(oldFiles).every(k=>k in files));
C("Late source sole changed file",eq(Object.keys(oldFiles).filter(k=>!eq(files[k],oldFiles[k])),[current[order[0]].source]));
C("Early source retained",eq(files[entry.source],oldFiles[entry.source])&&eq(files[entry.object],b.entry.files[entry.object]));
const helper=p.publication_helper.text,pre=p.publication_preflight.text,report=p.report.text,wrapper=p.wrapper.text,gate=p.gate.text;
C("publication9 unique",helper.includes("len(order) == 9 and len(set(order)) == 9"));
C("publication11 envelope",helper.includes('value["endpoint_audit_count"] == 11'));
C("publication11 actual",helper.includes('sum(len(pins["targets"][n]["endpoints"]) for n in selections) == 11'));
C("emitted selection count9",helper.includes('"selected_count": 9'));
C("publication order digest",helper.includes(cfg.target_order_sha256));
C("publication inventory pin",helper.includes(m.SOURCE_INVENTORY.current.blob));
C("unenveloped cap32 literal",helper.includes("len(selections) <= 32")&&load("r9:base:publication_helper").text.includes("len(selections) <= 32"));
C("preflight9 and11",pre.includes("len(order) == len(set(order)) == 9")&&pre.includes('envelope["endpoint_audit_count"] == 11'));
C("preflight current filename",pre.includes("accepted_object_publication9_envelope.py")&&!pre.includes("accepted_object_publication10_envelope.py"));
C("report exact helper equality",report.includes("assert sha(helper) == pins['publication_helper']['sha256'] == '"+p.publication_helper.current.sha256+"'"));
C("report9 and11",report.includes("len(pins['target_order']) == 9")&&report.includes("envelope['endpoint_audit_count'] == 11")&&report.includes("for name in pins['target_order']) == 11"));
C("wrapper exact current helper",wrapper.includes('PUBLISHER_SHA = "'+p.publication_helper.current.sha256+'"'));
C("wrapper actual440 context",wrapper.includes("CONTEXT_SHA = '"+b.selected.sha256+"'")&&wrapper.includes("len(ctx['modules']) == 440")&&wrapper.includes("len(ctx['files']) == 1060"));
C("wrapper43 groups",wrapper.split("len(c['accepted_after322_groups']) == 43").length===3);
C("wrapper prior439 literal",wrapper.includes("BASE439_SHA = '"+JSON.parse(load("r9:base:CONFIG").text).selected_context.sha256+"'")&&wrapper.includes("base426, base427, base438, base439):"));
C("historical10 helper",wrapper.includes('REQUIRED10_INPUTS_SHA = "'+group.original_publication_helper.sha256+'"'));
C("historical10 envelope",wrapper.includes('REQUIRED10_ENVELOPE_SHA = "'+group.original_caller_envelope.sha256+'"'));
C("historical10 caller",wrapper.includes('REQUIRED10_CALLER_SHA = "'+group.inputs_requirement.original_source_pins.sha256+'"'));
C("historical10 failed original",wrapper.includes("required10_group['original_master_status'] == 'failed'")&&wrapper.includes("required10_group['original_target_order'] == "+JSON.stringify(old.target_order))&&wrapper.includes("required10_group['original_dependency_count'] == 439"));
C("historical10 exact prefix",wrapper.includes("required10_group['original_completed_targets'] == "+JSON.stringify([b.entry.module]))&&wrapper.includes("required10_group['failed_target'] == "+JSON.stringify(order[0])));
C("historical10 exact-output dispatch",wrapper.includes("if root == Path(REQUIRED10_OUTPUT):")&&wrapper.includes("run_name='exact_original_required10_inputs_only'"));
C("ordinary Inputs fallback",wrapper.includes("return ordinary_inputs(root)"));
C("old Fresh16 group block literal",wrapper.includes(load("r9:historical_dispatch_block")));
C("old Fresh16 Inputs branch literal",wrapper.includes(load("r9:historical_inputs_branch")));
function fn(s,n){const hits=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)],i=hits.findIndex(x=>x[1]===n);return i<0?null:s.slice(hits[i].index,hits[i+1]?.index??s.length);}
for(const n of ["run","audit_axioms","download_pinned_artifact","verify_input_files","run_targets"])C("gate protected "+n,fn(gate,n)!==null&&fn(gate,n)===fn(load("r9:base:gate").text,n));
for(const n of ["need","sha","hash_file","guarded","write_json","valid_inventory","files","new_target","recovered_target","encode_object","copy_checked"])C("publication protected "+n,fn(helper,n)!==null&&fn(helper,n)===fn(load("r9:base:publication_helper").text,n));
C("CPU1200 wall1210",gate.includes("wall=1210")&&gate.includes("resource.RLIMIT_CPU, (1200, 1200)"));
C("common limits literal",["cpu_seconds","wall_seconds","address_space_bytes","threads"].every(k=>m.CONFIG.object.limits[k]===old.limits[k])&&m.CONFIG.object.limits.object_bytes===old.limits.object_limit_bytes&&m.CONFIG.object.limits.publication_target_cap===old.limits.default_publication_cap);
C("source repair native pending",load("r9:late_seven_peer").blob===cfg.source_repair.peer.blob&&m.SOURCE_INVENTORY.object.native_acceptance===false);
C("no caller/native entry",!load("r9:caller_created")&&!load("r9:activation"));
return {schema:"p196.required9.author-static-checks.v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",total:checks.length,passed:checks.filter(x=>x.pass).length,checks,closed_reuse:{program279:true,repair127:true,source35_and5:true},new_native_calls:0,old_matrix_replays:0};
}
