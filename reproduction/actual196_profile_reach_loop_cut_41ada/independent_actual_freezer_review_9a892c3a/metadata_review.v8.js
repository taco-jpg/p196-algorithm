
const {metadataSha256:H,utf8Bytes:U}=new Function(load("metadata_sha256_code")+";return {metadataSha256,utf8Bytes};")();
const m=load("loopcut_freezer_metadata_reads"), raw=load("loopcut_freezer_review_raw_files");
const source=load("loopcut_actual_freezer_source"), parent=load("loopcut_freezer_parent_source"), req=load("loopcut_actual_freezer_review_request");
const manifest=m["manifest.json"].json, layout=m["runtime_input_layout.json"].json, derivation=m["freezer_derivation.json"].json;
const j=p=>JSON.parse(raw[p].text), failures=[], groups={};
function check(group,label,value){groups[group]=(groups[group]||0)+1;if(!value)failures.push({group,label});}
function canonical(v){if(Array.isArray(v))return v.map(canonical);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])]));return v;}
const same=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
const remote=[];
for(const e of load("loopcut_actual_freezer_directory_entries"))if(e.type==="file")remote.push({path:e.name,git_blob:e.sha,bytes:e.size});
for(const [dir,tree]of Object.entries(load("loopcut_freezer_remote_subtrees")))for(const e of tree.tree)if(e.type==="blob")remote.push({path:dir+"/"+e.path,git_blob:e.sha,bytes:e.size});
const remoteMap=new Map(remote.map(r=>[r.path,r])), manifestMap=new Map(manifest.files.map(r=>[r.path,r]));
check("remote","unique272",remote.length===272&&remoteMap.size===272);
check("remote","manifest271",manifest.files.length===271&&manifest.file_count===271&&manifestMap.size===271);
for(const row of manifest.files){const got=remoteMap.get(row.path);check("remote",row.path,!!got&&got.git_blob===row.git_blob&&got.bytes===row.bytes);}
check("remote","manifest own immutable identity",remoteMap.get("manifest.json").git_blob===m["manifest.json"].git_blob&&remoteMap.get("manifest.json").bytes===U(m["manifest.json"].text).length);
for(const [path,value]of Object.entries({...m,...raw})){if(typeof value.text!=="string")continue;const pin=manifestMap.get(path);if(pin)check("raw_identity",path,H(value.text)===pin.sha256&&U(value.text).length===pin.bytes);}
check("source","new exact",H(source)===req.freezer_sha256&&U(source).length===43822);
check("source","accepted parent exact",H(parent)===derivation.parent_sha256&&derivation.parent_sha256==="06d3235e3043de08ee2b62c5c7df53be4d908ab0b3f186615e0332c97c47bf29");
check("source","counts84_91",derivation.edits.length===84&&derivation.edits.reduce((n,e)=>n+e.count,0)===91);
let forward=parent;
for(const [i,e]of derivation.edits.entries()){
 check("forward","before "+i,H(forward)===e.before_sha256);
 const at=[];let pos=forward.indexOf(e.old);while(pos!==-1){at.push(pos);pos=forward.indexOf(e.old,pos+e.old.length);}
 check("forward","positions "+i,same(at,e.positions)&&at.length===e.count);
 let next=forward;for(const p of [...e.positions].reverse())next=next.slice(0,p)+e.new+next.slice(p+e.old.length);
 check("forward","after "+i,H(next)===e.after_sha256);forward=next;
}
check("forward","complete",forward===source);
let inverse=source;
for(const [i,e]of [...derivation.edits].reverse().entries()){
 check("inverse","after "+i,H(inverse)===e.after_sha256);
 for(const p of [...e.result_positions].reverse()){check("inverse","slice "+i+" "+p,inverse.slice(p,p+e.new.length)===e.new);inverse=inverse.slice(0,p)+e.old+inverse.slice(p+e.new.length);}
 check("inverse","before "+i,H(inverse)===e.before_sha256);
}
check("inverse","complete",inverse===parent);
const body=(s,n)=>{const start=s.indexOf("\ndef "+n+"(");if(start<0)return null;const next=s.indexOf("\ndef ",start+1);return s.slice(start,next<0?s.length:next);};
for(const n of ["need","sha","load","dumped","write","imports"])check("helpers",n,body(source,n)!==null&&body(source,n)===body(parent,n));
check("source","no process/network imports",same([...source.matchAll(/^(?:import|from) ([A-Za-z_][\w.]*)/gm)].map(x=>x[1]),["pathlib","ast","hashlib","json"]));
check("source","exclusive three output files",source.includes("with path.open('xb')")&&["write(G / 'plan.json', dumped(plan))","write(G / 'run_first_replay.py', wrapper.encode())","write(G / 'freeze_receipt.json', dumped(receipt))"].every(s=>source.includes(s)));
check("source","prior output and official history refusal",source.includes("need(not (G / 'plan.json').exists() and not (G / 'run_first_replay.py').exists()")&&source.includes("need(not (G / 'invocations').exists() and not (G / 'transport_kernel_verification').exists()"));
const adopted=j("history/accepted_depth_freezer_source_review.json"), scopeReview=m["independent_scope_template_review.json"].json;
check("adopted","parent status",adopted.status==="PASS_PROFILE_REACH_DEPTH_ACTUAL_FREEZER_SOURCE"&&adopted.freezer_sha256===derivation.parent_sha256);
check("adopted","scope review exact",H(m["independent_scope_template_review.json"].text)===req.scope_review_sha256&&scopeReview.status==="PASS_PROFILE_REACH_LOOP_CUT_FIRST_OFFICIAL_SCOPE_TEMPLATE_SOURCE");
for(const [path,key]of [["run_first_replay.py.template","template_sha256"],["source_scope.py.inc","scope_sha256"],["replay_owned_module.py","helper_sha256"]])check("adopted",path,H(raw[path].text)===req[key]&&scopeReview[key]===req[key]);
const inputs=j("compile_preparation/harness/execution_inputs.json"), inv=j("compile_preparation/harness/import_inventory.json"), endpoints=j("compile_preparation/harness/endpoint_plan.json"), cr=j("original_compile_evidence/original_stdout/compiler_stage_receipt.json"), report=j("original_compile_evidence/original_stdout/compiled_only_report.json"), rootReview=j("original_compile_evidence/root_compiled_only_review.json"), depth=j("history/accepted_scope_preparation/references/proofs/depth/primary.json");
const root="/workspace/scratch/41adaf5a294f", d=root+"/profile_reach_loop_cut/first_compile", b=root+"/anchored_successor_normalization/native/lean", target="P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileReachLoopCut", targetSource=b+"/"+target.replaceAll(".","/")+".lean";
const original=Object.fromEntries(inputs.protected_files.map(r=>[r.path,r.sha256])), actual={...original,[targetSource]:req.source_sha256};
check("compile","1040 distinct inputs",inputs.protected_files.length===1040&&Object.keys(original).length===1040);
check("compile","1041 complete before/after",Object.keys(actual).length===1041&&same(actual,cr.protected_inputs_before)&&same(actual,cr.protected_inputs_after)&&cr.protected_inputs_unchanged===true);
check("compile","actual receipt and independent review",H(raw["original_compile_evidence/original_stdout/compiler_stage_receipt.json"].text)===req.compile_receipt_sha256&&H(raw["original_compile_evidence/root_compiled_only_review.json"].text)===req.compiled_only_review_sha256&&rootReview.compile_receipt_sha256===req.compile_receipt_sha256);
check("compile","same accepted source object",cr.source_sha256===req.source_sha256&&cr.object_sha256===req.object_sha256&&cr.object_bytes===182928&&rootReview.object_sha256===req.object_sha256&&rootReview.object_bytes===182928&&rootReview.source_sha256===req.source_sha256);
check("compile","actual strict success",cr.status==="COMPILER_SUCCESS"&&cr.returncode===0&&cr.official_replay===false&&cr.old_import_build===false&&cr.timeout_seconds===60&&cr.virtual_memory_limit_bytes===8589934592);
check("compile","strict command",cr.command.includes("-j1")&&cr.command.includes("-s262144")&&cr.command.includes("-DwarningAsError=true"));
check("compile","log identity",H(raw["original_compile_evidence/original_stdout/compiler_stage_log.log"].text)===cr.compiler_log_sha256);
check("compile","one actual target no official acceptance",report.status==="COMPILED_ONLY_OFFICIAL_PENDING"&&report.compile_helper_invocations===1&&report.new_target_compilations===1&&report.old_import_compiles===0&&report.old_proof_replays===0&&report.official_replays===0&&report.fresh_imported_axiom_audits===0&&report.full_kernel_acceptance===false);
check("compile","provider identity",report.source_commit==="714b5048370f5c398219e8b9694756343d82e19f"&&report.run_id===51808834293&&report.run_attempt===1&&rootReview.run===51808834293&&rootReview.job===160168863006);
check("compile","root original acceptance",rootReview.status==="PASS_ORIGINAL_STRICT_COMPILE_ONLY"&&rootReview.official_replay==="PENDING"&&rootReview.full_kernel_acceptance===false&&rootReview.check_count===21&&Object.values(rootReview.checks).every(x=>x===true));
const accepted={...depth.accepted_module_pins};for(const row of depth.modules)accepted[row.module]={source:row.source_sha256,object:row.object_sha256};
check("closure","actual accepted80",Object.keys(accepted).length===80&&depth.status==="PASS"&&depth.module_count===1&&depth.fresh_kernel_replays===1&&depth.fresh_endpoint_audits===8&&depth.incomplete_modules===0);
check("closure","logical80_81",inv.modules.length===80&&inv.accepted_dependency_modules===80&&inv.prospective_total_module_closure===81&&same(Object.keys(accepted).sort(),inv.modules.map(x=>x.module).sort()));
const graph={};for(const row of inv.modules){
 check("closure",row.module,accepted[row.module].source===row.source_sha256&&accepted[row.module].object===row.object_sha256);
 check("compile_import",row.module,actual[root+"/"+row.source]===row.source_sha256&&actual[root+"/"+row.object]===row.object_sha256);
 check("canonical_import_paths",row.module,root+"/"+row.source===b+"/"+row.module.replaceAll(".","/")+".lean"&&root+"/"+row.object===b+"/"+row.module.replaceAll(".","/")+".olean");
 graph[row.module]=row.direct_p196_imports;
}
graph[target]=inv.direct_p196_imports;
const reached=new Set(),todo=[target];while(todo.length){const n=todo.pop();if(reached.has(n))continue;check("closure_edges",n,Array.isArray(graph[n]));if(!graph[n])continue;reached.add(n);todo.push(...graph[n]);}
check("closure","reachable exact81",reached.size===81&&same([...reached].sort(),[...Object.keys(accepted),target].sort()));
const closure={...accepted,[target]:{source:req.source_sha256,object:req.object_sha256}};
check("closure","compiled report exact closure",same(report.complete_closure,closure));
check("endpoint","exact1",endpoints.module===target&&endpoints.module_count===1&&endpoints.endpoint_count===1&&same(endpoints.endpoints,["reachable_cut_seed_or_incoming"])&&endpoints.source_sha256===req.source_sha256);
const baseline=j("references/baseline_requirements.json"), combined=new Map();
check("baseline","exact1040_695",baseline.required_paths===1040&&baseline.destinations.length===1040&&baseline.distinct_payloads===695&&Object.keys(baseline.contents).length===695);
for(const row of baseline.destinations){check("baseline_input",row.path,original[row.path]===row.sha256&&row.bytes===baseline.contents[row.content_key].bytes&&row.sha256===baseline.contents[row.content_key].sha256);check("baseline_duplicate",row.path,!combined.has(row.path));combined.set(row.path,{sha256:row.sha256,bytes:row.bytes});}
for(const [path,row]of Object.entries(layout.aliases)){
 const entry=manifestMap.get(row.source_package_path),old=combined.get(path);
 check("alias",path,!!entry&&entry.sha256===row.sha256&&entry.bytes===row.bytes&&(!Object.hasOwn(row,"git_blob")||entry.git_blob===row.git_blob));
 check("alias_conflict",path,!old||old.sha256===row.sha256&&old.bytes===row.bytes);
 combined.set(path,{sha256:row.sha256,bytes:row.bytes});
}
for(const row of layout.same_packet_integrity_inputs){
 const entry=row.source_package_path==="manifest.json"?{sha256:H(m["manifest.json"].text),bytes:U(m["manifest.json"].text).length}:manifestMap.get(row.source_package_path);
 check("same_packet",row.source_package_path,!!entry);
 if(entry)combined.set(row.destination,{sha256:entry.sha256,bytes:entry.bytes});
}
const vars={ROOT:root,D:d,RC:root+"/profile_rc_least_witness",REVERSE:root+"/collector_reverse_correspondence",PROFILE:root+"/inactive_tail_concrete_witness",NATIVE:root+"/inactive_tail_canonicalization/native_witness",G:d+"/official_gate",OLD:root+"/inactive_tail_canonicalization",BRIDGE_ROOT:root+"/anchored_reachable_constructor",REACH:root+"/anchored_reachable_normalization",A:root+"/anchored_successor_normalization",INTAKE:d+"/original_compile_evidence"};
const constants=Object.fromEntries([...source.matchAll(/^([A-Z][A-Z_]*) = '([^']*)'$/gm)].map(x=>[x[1],x[2]]));
const pinBlock=source.slice(source.indexOf("    for path, pin in ["),source.indexOf("    bridge, reachable, anchored"));
const pins=[...pinBlock.matchAll(/\(([A-Z][A-Z_]*) \/ '([^']+)', ([A-Z][A-Z_]*)\)/g)].map(x=>({path:vars[x[1]]+"/"+x[2],constant:x[3],sha256:constants[x[3]]}));
check("literal_reads","exact39",pins.length===39);
for(const pin of pins)check("literal_reads",pin.path,combined.get(pin.path)?.sha256===pin.sha256);
const fresh=req.fresh_runtime_destination,ready=d+"/hosted_runtime/NATIVE_RUNTIME_READY.json";
check("runtime","original READY explicit",combined.get(ready)?.sha256===req.original_ready_sha256&&!Object.hasOwn(original,ready));
check("runtime","fresh disjoint",fresh===layout.fresh_official_runtime_destination&&fresh!==ready.slice(0,ready.lastIndexOf("/"))&&![...combined.keys()].some(p=>p===fresh||p.startsWith(fresh+"/")));
check("depth_protection","original1188",Object.keys(depth.protected_inputs).length===1188);
for(const [key,pin]of Object.entries(depth.protected_inputs)){const path=key.startsWith("/")?key:root+"/"+key;check("depth_protection",key,combined.get(path)?.sha256===pin);}
const preserved=j("original_compile_evidence/compiled_result_manifest.json");
check("custody","manifest51plusSelf",preserved.files.length===51&&preserved.original_body_count===20&&preserved.raw_json_reserialized===false&&preserved.source_compile_calls_in_original_run===1&&preserved.official_replays===0&&preserved.full_kernel_acceptance===false);
for(const row of preserved.files){const got=manifestMap.get("original_compile_evidence/"+row.path);check("custody",row.path,!!got&&got.sha256===row.sha256&&got.bytes===row.bytes);}
const records=j("original_compile_evidence/metadata/original_stdout_inventory.json").records;
check("custody","23 original roles",records.length===23&&new Set(records.map(x=>x.role)).size===23);
const selected=Object.fromEntries(preserved.files.filter(x=>x.path.startsWith("original_stdout/")&&x.path.split("/").length===2).map(x=>[x.path.split("/")[1].split(".")[0],x]));
const present=records.filter(x=>x.status==="EXACT_RAW_BYTES"),absent=records.filter(x=>x.status==="ABSENT_FROM_THIS_EXECUTION");
check("custody","20 original bodies",Object.keys(selected).length===20&&present.length===20&&absent.length===3);
for(const r of present)check("custody_role",r.role,selected[r.role]?.sha256===r.sha256&&selected[r.role]?.bytes===r.bytes);
check("custody","exact absent roles",same(absent.map(x=>x.role).sort(),["coordinator_failure","native_runtime_failed","restoration_failure"]));
const oldFailure=j("original_compile_evidence/history/original_zero_compiler_failure_51802359926/coordinator_failure.json"),oldRest=j("original_compile_evidence/history/original_zero_compiler_failure_51802359926/restoration_failure.json"),oldObs=j("original_compile_evidence/history/original_zero_compiler_failure_51802359926/observation.json");
check("old_failure","original zero-target restoration failure",oldFailure.phase==="EXACT_INPUT_RESTORATION"&&oldFailure.compile_helper_invocations===0&&oldFailure.official_replays===0&&oldFailure.old_import_compiles===0&&oldFailure.old_proof_replays===0&&oldFailure.http_status===null);
check("old_failure","actual transport class not fabricated compile",oldRest.error_class==="RemoteDisconnected"&&oldRest.p196_compilations===0&&oldRest.p196_replays===0&&oldObs.run_id===51802359926&&oldObs.job_id===160148281629&&oldObs.original_new_target_compilations===0&&oldObs.source_installed===false&&oldObs.actual_new_object_observed===false&&oldObs.original_http_status===null);
for(const [path,prefix]of [["compile_preparation/source_manifest.json","compile_preparation/"],["history/accepted_scope_preparation/manifest.json","history/accepted_scope_preparation/"]]){
 const set=j(path);for(const row of set.files){const got=manifestMap.get(prefix+row.path);check("retained_parent_scope",prefix+row.path,!!got&&got.sha256===row.sha256&&got.bytes===row.bytes);}
}
const result={schema:"p196-loop-cut-actual-freezer-independent-metadata-inspection-v1",status:failures.length?"BLOCKED":"PASS_SOURCE_METADATA_ONLY",reviewed_commit:"9a892c3a55115a8d34a022dcdad1148cbeb05463",check_count:Object.values(groups).reduce((a,b)=>a+b,0),groups,failures,remote_files:remote.length,raw_texts:Object.keys(raw).length+Object.keys(m).length+2,source_operations:84,source_substitutions:91,helpers_unchanged:6,source_program_calls:0,Python_AST_calls:0,freezer_calls:0,restoration_calls:0,compiler_calls:0,checker_calls:0,controls:0,archive_calls:0,original_log_decodes:0};
store("loopcut_freezer_independent_metadata_result",result);
store("loopcut_freezer_independent_remote_rows",remote);
store("loopcut_freezer_independent_literal_pins",pins);
text(result);
