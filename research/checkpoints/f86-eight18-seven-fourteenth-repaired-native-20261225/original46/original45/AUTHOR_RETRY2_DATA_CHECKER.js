// Author-only pure DATA checker. Call verifyR2 with exact packet/base texts, authenticated rows, configuration and standard SHA256/Git-SHA1 functions. It does not load or execute any project, native, controller, helper, model or provider code.
function verifyR2(d,H,G){
 const checks=[],ck=(name,ok)=>checks.push({check:name,passed:!!ok});
 const bin=t=>unescape(encodeURIComponent(t)),pin=t=>{const s=bin(t);return{bytes:s.length,sha256:H(s),git_blob_sha1:G("blob "+s.length+"\0"+s),mode:"100644"}};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),get=p=>d.put[p]??d.base[p],baseMap=Object.fromEntries(d.baseRows.map(r=>[r.path,r])),map=Object.fromEntries(d.rows.map(r=>[r.path,r]));
 const req=JSON.parse(get("CONTROL_REVIEW_REQUIREMENTS.json")),pins=JSON.parse(get("gate_pins.json")),review=JSON.parse(get("INDEPENDENT_CONTROL_REVIEW.json"));
 ck("exact1357_actual_R1_baseline",d.baseRows.length===1357);
 ck("all_current_paths_unique",Object.keys(map).length===d.rows.length);
 for(const r of d.baseRows){
  const p=d.modified.includes(r.path)?d.cfg.prior_prefix+"/"+r.path:r.path,q=map[p];
  ck("preserve_original:"+r.path,!!q&&["bytes","sha256","git_blob_sha1","mode"].every(k=>q[k]===r[k]));
 }
 for(const [p,t]of Object.entries(d.put)){
  const actual=pin(t),r=map[p];
  ck("whole_current_text:"+p,!!r&&["bytes","sha256","git_blob_sha1","mode"].every(k=>r[k]===actual[k]));
 }
 for(const r of d.rows){ck("regular_safe_path:"+r.path,r.mode==="100644"&&!r.path.startsWith("/")&&!r.path.split("/").some(x=>["",".",".."].includes(x))&&!r.path.includes("\\")&&!r.path.includes("TRANSFER_PRIVATE"));}
 const apply=(text,groups)=>{for(const g of groups){ck("unique_forward:"+g.label,text.split(g.before).length-1===g.count);text=text.replace(g.before,g.after);}return text};
 const inverse=(text,groups)=>{for(const g of [...groups].reverse()){ck("unique_inverse:"+g.label,text.split(g.after).length-1===g.count);text=text.replace(g.after,g.before);}return text};
 const cd=JSON.parse(get("CONTROLLER_DELTA.json")),wd=JSON.parse(get("WORKFLOW_DELTA.json"));
 ck("controller_groups1",cd.groups.length===1);ck("workflow_groups8",wd.groups.length===8);
 ck("controller_forward",apply(d.base["run_gate.py"],cd.groups)===get("run_gate.py"));
 ck("controller_inverse",inverse(get("run_gate.py"),cd.groups)===d.base["run_gate.py"]);
 ck("workflow_forward",apply(d.base["WORKFLOW.yml"],wd.groups)===get("WORKFLOW.yml"));
 ck("workflow_inverse",inverse(get("WORKFLOW.yml"),wd.groups)===d.base["WORKFLOW.yml"]);
 ck("all_controller_functions_identical",get("run_gate.py").slice(get("run_gate.py").indexOf("\ndef need("))===d.base["run_gate.py"].slice(d.base["run_gate.py"].indexOf("\ndef need(")));
 const stage=get("run_gate.py").slice(get("run_gate.py").indexOf("        def stage("),get("run_gate.py").indexOf("        def stage(")+3921);
 ck("native_stage3921_cf701",pin(stage).bytes===3921&&pin(stage).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 for(const p of ["accepted_imports.json","ACCEPTED44_HANDOFF.json","EIGHT18_ACCEPTED_COMPONENT.json","ENDPOINTS.json","EXACT_SOURCE_CLOSURE.json","ACTUAL_NATIVE_CLAIM.json","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","runtime_manifest.json","sources/OuterElevenTenEightEighteenTenthSupport.lean.txt","audits/OuterElevenTenEightEighteenTenthSupport.lean.txt"]){
  ck("immutable_critical:"+p,["bytes","sha256","git_blob_sha1","mode"].every(k=>map[p][k]===baseMap[p][k]));
 }
 ck("complete_original44_manifest",JSON.parse(d.base["accepted_imports.json"]).imports.length===44&&map["accepted_imports.json"].sha256===baseMap["accepted_imports.json"].sha256);
 const claim=JSON.parse(get("ACTUAL_NATIVE_CLAIM.json")).task;
 ck("fence2_snapshot_exact",claim.fence===2&&claim.agentNumber===64&&claim.owner==="bowen"&&claim.taskId==="p196-r64-eight18-tenth-native-44-1-1"&&claim.updatedAt===1798266622242&&claim.expiresAt===1798267522242&&claim.expiresAt-claim.updatedAt===900000&&claim.status==="active"&&claim.resultEventId===null);
 ck("strict_fence_guard_unchanged",get("run_gate.py").includes('claim["fence"] == pins.get("native_task_fence")')&&get("run_gate.py").includes('type(pins.get("native_task_fence")) is int and pins["native_task_fence"] > 0'));
 ck("disabled_and_pending",pins.enabled===false&&pins.native_task_fence===2&&review.status==="PENDING_GENUINE_INDEPENDENT_CURRENT_R2_CONTROLS_REVIEW"&&pins.activation_blockers.length===2);
 ck("scope44_1_1_3",same(pins.new_scope,d.cfg.scope)&&same(req.approved_scope,d.cfg.scope));
 ck("exact_limits_unchanged",same(pins.limits,d.oldPins.limits)&&same(req.approved_limits,d.oldPins.limits));
 ck("source_authorities_unchanged",same(pins.source_authorities,d.oldPins.source_authorities)&&same(pins.targets,d.oldPins.targets)&&same(pins.runtime,d.oldPins.runtime));
 ck("new_route_consistency",pins.proposed_branch===d.cfg.branch&&pins.proposed_workflow===d.cfg.workflow&&get("run_gate.py").includes("BRANCH = '"+d.cfg.branch+"'")&&get("WORKFLOW.yml").includes("branches: ["+d.cfg.branch+"]")&&get("WORKFLOW.yml").includes("refs/heads/"+d.cfg.branch)&&get("WORKFLOW.yml").includes("live=Path('"+d.cfg.workflow+"')")&&get("WORKFLOW.yml").includes("P196_TEN_CONTINUATIONS_PACKET: "+d.cfg.root));
 ck("outer90_unchanged",get("WORKFLOW.yml").includes("timeout-minutes: 90"));
 ck("metadata_check_before_cache",get("WORKFLOW.yml").indexOf(' --check\n')<get("WORKFLOW.yml").indexOf('CACHE_BASENAME =')&&get("WORKFLOW.yml").indexOf(' --check\n')>=0);
 const src=get(d.cfg.unit_prefix+"/reference/PROPOSED_SOURCE_PRESEED.py.txt"),obj=get(d.cfg.unit_prefix+"/PROPOSED_OBJECT_PRESEED.py.txt"),combo=get(d.cfg.unit_prefix+"/PROPOSED_SOURCE_THEN_OBJECT.py.txt");
 ck("exact_unit_source_prefix",combo===src+"\n"+obj&&bin(src).length===3236&&bin(obj).length===10697&&bin(combo).length===13934);
 const indent=t=>t.split("\n").slice(0,-1).map(s=>"          "+s).join("\n")+"\n";
 ck("exact_unit_in_workflow",get("WORKFLOW.yml").split(indent(combo)).length-1===1);
 ck("no_unit_adaptations",JSON.parse(get("CACHE_OBJECT_TRANSPORT_BINDING.json")).adaptations.length===0);
 const cr=JSON.parse(get(d.cfg.unit_review_prefix+"/INDEPENDENT_OBJECT_CACHE_REVIEW.json"));
 ck("genuine_unit_review_actual_schema",cr.schema===1&&cr.status==="PASS_AUTHENTICATED_OBJECT_CACHE_TRANSPORT_UNIT_REVIEW_UNEXECUTED"&&cr.candidate.commit===d.cfg.unit_commit&&cr.whole_native_gate_approval===false);
 ck("unit_review_exact29183",pin(get(d.cfg.unit_review_prefix+"/INDEPENDENT_OBJECT_CACHE_REVIEW.json")).bytes===29183&&pin(get(d.cfg.unit_review_prefix+"/INDEPENDENT_OBJECT_CACHE_REVIEW.json")).sha256==="44d319631bed520b33dff7d8387d5b980921a03e01c521d687122ca0c5905b33");
 const cm=JSON.parse(get("object_cache_carrier/MANIFEST.json")),manifest=JSON.parse(d.base["accepted_imports.json"]);
 ck("original_row42_object_unchanged",same(cm.original_provider,manifest.imports[42].object)&&same(cm.original_acceptance,manifest.imports[42].original_acceptance)&&manifest.imports[42].source.original_mode===null&&manifest.imports[42].object.original_mode===420);
 ck("strict22_carrier",cm.chunks.length===22&&map["object_cache_carrier/MANIFEST.json"].sha256==="42cd817b060698bdeacd9f384a5e6a22082bd8c77ae9c91ee95d2a5463a6a4e1");
 for(const part of cm.chunks){const p="object_cache_carrier/"+part.path,t=get(p),r=map[p];ck("carrier_part:"+part.index,t.endsWith("\n")&&t.split("\n").length===2&&!t.includes("\r")&&part.index>=0&&["bytes","sha256","git_blob_sha1","mode"].every(k=>r[k]===part[k]));}
 ck("whole_canonical_carrier_verified",d.carrierWhole.passed===true&&d.carrierWhole.bytes===5613389&&d.carrierWhole.sha256==="3fda5b70fceb126c7990a007d8512734fa9492aee40ef6e902a60f69f428a712");
 const failure=JSON.parse(get("CACHE_OBJECT_TRANSPORT_BINDING.json")).observed_original_retry1;
 ck("authentic_native0_failure",failure.head===d.cfg.baseline_commit&&failure.native_processes_started===0&&failure.stages.length===0&&failure.targets.length===0&&failure.failed_input_pointer==="/imports/42/object"&&failure.original_log_acquisitions===1&&failure.original_artifact_acquisitions_at_this_freeze===0&&failure.row43_availability==="UNKNOWN_NOT_REACHED");
 const immutable=Object.fromEntries(Object.entries(pins.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"));
 ck("complete_current_pin_map",Object.keys(pins.files).length===d.rows.length-1&&d.rows.filter(r=>r.path!=="gate_pins.json").every(r=>pins.files[r.path]===r.sha256));
 ck("exact_review_descriptor",same(pins.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:pins.files["INDEPENDENT_CONTROL_REVIEW.json"]}));
 ck("requirements_counts",req.current_packet_files===d.rows.length&&req.required_pin_count===d.rows.length-1&&req.required_immutable_approvals===Object.keys(immutable).length);
 ck("eight_code_hashes",Object.keys(req.approved_code_sha256).length===8&&Object.entries(req.approved_code_sha256).every(([p,h])=>pins.files[p]===h)&&req.approved_workflow_sha256===pins.files["WORKFLOW.yml"]&&req.approved_input_handoff_sha256===pins.files["ACCEPTED44_HANDOFF.json"]);
 const conf=JSON.parse(get("CONFIG_DELTA.json")),recovered=JSON.parse(get("gate_pins.json"));
 for(const group of conf.groups){ck("config_after:"+group.field,same(recovered[group.field],group.after));recovered[group.field]=group.before;}
 recovered.files=d.oldPins.files;
 ck("full_config_inverse",JSON.stringify(recovered,null,2)+"\n"===d.base["gate_pins.json"]);
 for(const k of Object.keys(d.oldPins).filter(k=>!["enabled","control_review","activation_blockers","proposed_branch","proposed_workflow","files"].includes(k)))ck("unchanged_config:"+k,same(pins[k],d.oldPins[k]));
 ck("no_active_workflow_file",!d.rows.some(r=>r.path.startsWith(".github/")));
 ck("actual_resolving_sole_parent",JSON.parse(get("PUBLICATION_ANCESTRY.json")).sole_parent===d.cfg.parent&&d.cfg.parent==="cc6b268aed3605de1c861801f4d5173c83ac34d5");
 return {schema:1,status:checks.every(x=>x.passed)?"PASS_AUTHOR_DATA_ONLY":"AUTHOR_DATA_CHECK_FAILURE",check_count:checks.length,failed:checks.filter(x=>!x.passed),checks,qualification:"JavaScript DATA identity and text-composition validation only. No Python AST, controller, --check, helper, cache preseed, Lean, model, original provider or ref execution. Independent current controls review remains pending."};
}
