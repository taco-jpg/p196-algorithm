function verifyIndependentFourGate(F,E,H) {
 "use strict";
 const checks=[],ids=new Set(),same=(a,b)=>H.canon(a)===H.canon(b);
 const check=(id,ok,detail)=>{if(ids.has(id))throw Error("Duplicate check "+id);ids.add(id);const r={check:id,passed:!!ok};if(detail!==undefined)r.detail=detail;checks.push(r);return !!ok;};
 const j=p=>{if(typeof F[p]!=="string")throw Error("Missing complete current DATA "+p);return JSON.parse(F[p]);};
 const fp=s=>H.pins(s),count=(s,x)=>s.split(x).length-1;
 const identity=(a,b)=>a&&b&&["bytes","sha256","git_blob_sha1"].every(k=>a[k]===b[k]);
 const leafRows=t=>t.tree.filter(x=>x.type==="blob").map(x=>({path:x.path,mode:x.mode,bytes:x.size,git_blob_sha1:x.sha}));
 const rows=E.rows.slice().sort((a,b)=>a.path.localeCompare(b.path)),by=new Map(rows.map(r=>[r.path,r]));
 const actual=leafRows(E.current_tree),actualBy=new Map(actual.map(r=>[r.path,r]));
 const pins=j("gate_pins.json"),req=j("CONTROL_REVIEW_REQUIREMENTS.json"),controller=F["run_gate.py"],workflow=F["WORKFLOW.yml"];
 const expectedScope={accepted_inputs:48,new_modules:4,new_endpoints:4,native_stages:12};
 const expectedLimits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864};
 check("candidate_exact_raw_commit",E.current_commit.sha==="fb21352e50e39bf6f7cd8080e47a1a863723455f"&&E.current_commit.tree.sha==="523fb5d1cd5d6438024d7a528c83607d05cdfcd0"&&same(E.current_commit.parents.map(p=>p.sha),["7336894423f436fc56f762c43ab3be92ac1fd31b"]));
 check("current_exact_complete_packet",E.current_tree.sha==="0b403b8e36099f811c6b760cd6be06b269dbe058"&&E.current_tree.truncated===false&&E.current_tree.tree.length===3354&&actual.length===2803&&by.size===2803);
 const serialized=H.treeFromFiles(rows);
 check("all_leaf_rows_recreate_current_packet",serialized.sha===E.current_tree.sha);
 for(const r of actual)check("current_git_leaf/"+r.path,!!by.get(r.path)&&["path","mode","bytes","git_blob_sha1"].every(k=>by.get(r.path)[k]===r[k])&&["100644","100755"].includes(r.mode));
 for(const t of E.current_tree.tree.filter(x=>x.type==="tree"))check("current_git_subtree/"+t.path,serialized.trees[t.path]?.sha===t.sha);
 check("current_git_tree_census",Object.keys(serialized.trees).length===552);
 for(const [name,s] of Object.entries(E.spines)){
  let cursor=s.tree;
  for(let i=0;i<s.steps.length;i++){const step=s.steps[i],entry=step.body.tree.find(r=>r.path===step.segment);
   check("authoritative_path/"+name+"/"+i,step.body.sha===cursor&&step.body.truncated===false&&H.gitTreeHash(step.body.tree)===cursor&&entry?.type==="tree");cursor=entry?.sha;}
  check("authoritative_path_leaf/"+name,cursor===s.leaf);
 }
 for(let i=0;i<3;i++){const a=E.spines.current.steps[i],b=E.spines.parent.steps[i];check("outside_packet_unchanged/"+i,same(a.body.tree.filter(r=>r.path!==a.segment),b.body.tree.filter(r=>r.path!==b.segment)));}
 const parent=leafRows(E.parent_tree),parentBy=new Map(parent.map(r=>[r.path,r]));
 const additions=actual.filter(r=>!parentBy.has(r.path)).map(r=>r.path).sort();
 const modifications=actual.filter(r=>parentBy.has(r.path)&&!same(r,parentBy.get(r.path))).map(r=>r.path).sort();
 check("exact_early_parent_delta",parent.length===8&&additions.length===2795&&same(modifications,["ACTUAL_NATIVE_CLAIM.json","CURRENT_CONTROLLER_DELTA.json","gate_pins.json","run_gate.py"])&&parent.every(r=>by.has(r.path)));
 for(const r of parent){const retained=by.get("prior/fence2_early/"+r.path);check("all_eight_early_bodies_preserved/"+r.path,retained&&r.mode===retained.mode&&r.bytes===retained.bytes&&r.git_blob_sha1===retained.git_blob_sha1);}
 check("pins_count_and_disabled",pins.enabled===false&&Object.keys(pins.files).length===2802&&Object.keys(pins.files).every(p=>p!=="gate_pins.json")&&same(pins.new_scope,expectedScope)&&same(pins.limits,expectedLimits));
 for(const r of rows)check("operative_file_sha/"+r.path,r.path==="gate_pins.json"?identity(r,fp(F[r.path])):pins.files[r.path]===r.sha256);
 const wholePaths=Object.keys(F).sort();
 for(const p of wholePaths)check("whole_current_body/"+p,identity(fp(F[p]),by.get(p)));
 check("complete_current_read_receipts",same(E.reads.map(r=>r.path).sort(),wholePaths)&&E.reads.every(r=>r.whole===true&&identity(r,by.get(r.path))));
 for(const r of E.reads.filter(r=>r.route==="same_current_authenticated_blob_alias"))check("whole_current_alias/"+r.path,F[r.path]===F[r.source_path]&&by.get(r.path).git_blob_sha1===by.get(r.source_path).git_blob_sha1);
 const oldRows=j("ACTUAL47_BASELINE_ROWS.json").rows,oldTree=leafRows(E.baseline_tree),oldBy=new Map(oldTree.map(r=>[r.path,r]));
 const oldPins=j("prior/five_actual/gate_pins.json"),pres=j("ACTUAL47_BASELINE_PRESERVATION.json");
 check("actual_2497_baseline_tree",E.baseline_tree.sha==="8ae6adf0284e4b253c8cdbe2bc3d8fdc6eecf751"&&E.baseline_tree.truncated===false&&oldTree.length===2497&&oldRows.length===2497&&H.treeFromFiles(oldRows).sha===E.baseline_tree.sha);
 check("baseline_preservation_census",pres.baseline_commit==="ffda28338edc3a97118b97b9b44aa9757c2832b5"&&pres.files.length===2497&&pres.unchanged_paths===2463&&pres.exact_overwritten_copies===34&&pres.original_aggregate_failed===true);
 const preserved=new Map(pres.files.map(r=>[r.original_path,r]));
 for(const r of oldRows){const b=oldBy.get(r.path),p=preserved.get(r.path),now=p&&by.get(p.current_path);
  check("baseline_actual_and_current_identity/"+r.path,b&&p&&now&&["mode","bytes","git_blob_sha1"].every(k=>b[k]===r[k]&&p[k]===r[k]&&now[k]===r[k])&&p.sha256===r.sha256&&now.sha256===r.sha256);
  check("baseline_exact_original_pin/"+r.path,r.path==="gate_pins.json"?identity(r,fp(F["prior/five_actual/gate_pins.json"])):oldPins.files[r.path]===r.sha256);
 }
 const priorReview=j("prior/five_actual/INDEPENDENT_CONTROL_REVIEW.json");
 check("genuine_prior_control_approval",fp(F["prior/five_actual/INDEPENDENT_CONTROL_REVIEW.json"]).sha256==="dddcc17a5a4641fc0ac27693b37f7161c7956838a8b2c4cc9c7e4759faf5d8df"&&priorReview.status==="PASS_EIGHT18_SEVEN_FOURTEENTH_REPAIRED47_SOURCE_CONTROL_REVIEW_INACTIVE"&&same(priorReview.approved_scope,{accepted_inputs:47,new_modules:5,new_endpoints:5,native_stages:15}));
 check("old_active_review_descriptor",oldPins.enabled===true&&same(oldPins.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:fp(F["prior/five_actual/INDEPENDENT_CONTROL_REVIEW.json"]).sha256}));
 check("all_original_approval_rows",same(priorReview.approved_immutable_input_sha256,Object.fromEntries(Object.entries(oldPins.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"))));
 for(const file of ["CURRENT_CONTROLLER_DELTA.json","CURRENT_WORKFLOW_DELTA.json"]){
  const d=j(file),expectedCount=file.includes("CONTROLLER")?15:9;
  check("delta_group_count/"+file,d.groups.length===expectedCount&&d.whole_inverse_exact===true);
  check("delta_whole_endpoints/"+file,identity(fp(F[d.baseline_file]),d.before)&&identity(fp(F[d.current_file]),d.after));
  let text=F[d.baseline_file];
  for(let k=0;k<d.groups.length;k++){const g=d.groups[k];check("delta_forward_count/"+file+"/"+k,count(text,g.before)===g.count&&identity(fp(g.before),g.before_identity)&&identity(fp(g.after),g.after_identity));text=text.split(g.before).join(g.after);}
  check("delta_exact_forward/"+file,text===F[d.current_file]);
  for(let k=d.groups.length-1;k>=0;k--){const g=d.groups[k];check("delta_inverse_count/"+file+"/"+k,count(text,g.after)===g.count);text=text.split(g.after).join(g.before);}
  check("delta_exact_inverse/"+file,text===F[d.baseline_file]);
 }
 const cd=j("CURRENT_CONFIG_DELTA.json"),before=JSON.parse(JSON.stringify(oldPins)),after=JSON.parse(JSON.stringify(pins));
 delete before.files;delete after.files;
 const forward=JSON.parse(JSON.stringify(before));
 check("sixteen_config_groups",cd.groups.length===16&&cd.group_count===16&&cd.excluded_dynamic_field==="files");
 for(const g of cd.groups){check("config_original_field/"+g.field,Object.hasOwn(forward,g.field)===g.before_present&&(!g.before_present||same(forward[g.field],g.before)));if(g.after_present)forward[g.field]=g.after;else delete forward[g.field];}
 check("config_complete_forward",same(forward,after));
 for(const g of cd.groups.slice().reverse()){check("config_current_field/"+g.field,Object.hasOwn(forward,g.field)===g.after_present&&(!g.after_present||same(forward[g.field],g.after)));if(g.before_present)forward[g.field]=g.before;else delete forward[g.field];}
 check("config_complete_inverse",same(forward,before));
 for(const k of ["toolchain","limits","runtime"])check("original_runtime_resource_config/"+k,same(oldPins[k],pins[k]));
 const nb=j("NATIVE_BODY_BINDING.json"),extractNative=s=>s.slice(s.indexOf(nb.begin_marker),s.indexOf(nb.end_marker));
 check("unchanged_native_3921",extractNative(controller)===extractNative(F[nb.baseline_file])&&identity(fp(extractNative(controller)),nb.body)&&nb.body.bytes===3921&&nb.body.sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 const auth=j("CURRENT_AUTHORITY_BINDINGS.json");
 for(const [key,tree,prefix] of [["source_review",E.repair_tree,"current_repair/"],["root_admission",E.admission_tree,"accepted_seven/admission_packet/"],["original_selected",E.selected_tree,"original_failure/current_selected/"]]){
  const a=auth[key],arows=a.rows,actualRows=leafRows(tree),amap=new Map(actualRows.map(r=>[r.path,r]));
  check("graft_complete_tree/"+key,tree.truncated===false&&tree.sha===a.tree&&arows.length===actualRows.length&&H.treeFromFiles(arows).sha===tree.sha);
  for(const r of arows){const x=amap.get(r.path),y=by.get(prefix+r.path);check("graft_exact_leaf/"+key+"/"+r.path,x&&y&&["mode","bytes","git_blob_sha1"].every(k=>x[k]===r[k]&&y[k]===r[k])&&y.sha256===r.sha256);}
 }
 for(const gpath of ["CURRENT_SOURCE_BODY_BINDINGS.json","CURRENT_REPAIR_BODY_BINDINGS.json"]){const g=j(gpath);for(const r of g.rows)check("retained_source_binding/"+gpath+"/"+r.path,identity(by.get(g.current_prefix+r.path),r)&&by.get(g.current_prefix+r.path).mode===r.mode);}
 const schemaFix=j("CURRENT_ACCEPTANCE_SCHEMA_CORRECTION.json"),change=schemaFix.controller_change,intermediate=F[change.before_file];
 const currentStart=intermediate.indexOf("def validate_original_authority("),currentEnd=intermediate.indexOf("\ndef preflight(",currentStart),beforeCurrent=intermediate.slice(currentStart,currentEnd);
 check("schema_fix_exact_current_function",count(beforeCurrent,change.before)===1&&intermediate.slice(0,currentStart)+beforeCurrent.replace(change.before,change.after)+intermediate.slice(currentEnd)===controller);
 check("schema_fix_complete_inverse",controller.replace(change.after,change.before)===intermediate&&identity(fp(intermediate),change.before_identity)&&identity(fp(controller),change.after_identity));
 const historicalFailed=j(schemaFix.failed_data_report.file);
 check("historical_failed_data_preserved",historicalFailed.check_count===11315&&historicalFailed.failed===3&&identity(fp(F[schemaFix.failed_data_report.file]),schemaFix.failed_data_report)&&schemaFix.native_or_controller_failure_observed===false);
 const fence=j("FENCE3_AUTHORITY_AMENDMENT.json"),fdelta=fence.controller_exact_change,oldF2=F["prior/fence2_early/run_gate.py"];
 check("fence_two_to_three_only",count(oldF2,fdelta.before)===1&&oldF2.replace(fdelta.before,fdelta.after)===intermediate&&identity(fp(oldF2),fdelta.before_identity)&&identity(fp(intermediate),fdelta.after_identity));
 const claim=j("ACTUAL_NATIVE_CLAIM.json");
 check("genuine_fence_three_snapshot",same(claim.task,{taskId:"p196-r64-eight18-twelfth-fourteenth-repair-native-48-4-4",agentNumber:64,owner:"bowen",fence:3,expiresAt:1798317859856,status:"active",resultEventId:null,updatedAt:1798316959856})&&claim.snapshot_not_live_lease_assertion===true&&pins.native_task_fence===3);
 const imports=j("accepted_imports.json").imports,oldImports=j("prior/five_actual/accepted_imports.json").imports;
 check("accepted48_unique_and_old47_exact",imports.length===48&&new Set(imports.map(r=>r.module)).size===48&&oldImports.length===47&&same(imports.slice(0,47),oldImports));
 const adapter=j("SEVEN_PROVIDER_ADAPTER.json"),rich=JSON.parse(JSON.stringify(imports[47]));
 for(const g of adapter.exact_additions){const [head,key]=g.path.split("/");check("seven_exact_provider_alias/"+g.path,rich[head][key]===g.value);delete rich[head][key];}
 check("only_three_provider_aliases",adapter.exact_additions.length===3&&same(rich,adapter.original_source_record)&&same(imports[47],adapter.operative_record)&&imports[47].source.original_mode===420&&imports[47].object.original_mode===420);
 const seven=j("accepted_seven/ROOT_NATIVE_ACCEPTANCE.json"),run=j("accepted_seven/run.json"),name=imports[47].module,stages=run.stages.slice(0,3),target=seven.targets[0];
 check("genuine_seven_prefix_counts",seven.status==="GENUINE_ROOT_ORIGINAL_NATIVE_PREFIX_ADMISSION"&&seven.accepted_modules===1&&seven.accepted_endpoints===1&&seven.accepted_inputs_before===47&&seven.branch_closure_count_after===48&&seven.targets.length===1&&target.module===name);
 check("seven_only_original_prefix_passed",run.status==="failed"&&run.source_commit==="ffda28338edc3a97118b97b9b44aa9757c2832b5"&&run.stages.length===4&&run.native_processes_started===4&&run.native_launch_attempts===4&&same(stages.map(s=>s.stage),["compile","official_replay","imported_audit"])&&stages.every(s=>s.module===name&&s.returncode===0&&s.status==="passed"));
 check("failed_zero_and_unattempted_not_promoted",run.stages[3].returncode===1&&run.stages[3].stage==="compile"&&run.stages[3].module.endsWith(".OuterElevenTenEightEighteenTwelfthZero")&&seven.excluded_target.status==="FAILED_COMPILE_NOT_ACCEPTED"&&seven.unattempted_targets.length===3&&seven.unattempted_targets.every(t=>t.native_stages===0&&t.object===null));
 check("original_seven_object_complete_fresh_saved_read",E.binary.whole===true&&E.binary.original_provider_requests===0&&E.binary.bytes===1721120&&E.binary.sha256==="d00b627f507d801d439ee9ab4004214d846dd3f13c017968f4ce9896f0a32b7f"&&E.binary.git_blob_sha1==="a1abae0f49e75e701353fc601b1288f2aafe11b5"&&E.binary.crc32==="df18eb52"&&E.binary.original_mode===420&&E.binary.current_git_mode==="100644");
 check("seven_current_object_alias",identity(by.get("accepted_seven/OuterElevenTenEightEighteenZeroTwelfthSeven.olean"),E.binary)&&identity(imports[47].object,E.binary)&&imports[47].trace_sha256===null&&imports[47].canonical_replay_key===null);
 const sevenAxioms=["propext","Classical.choice","Quot.sound"];
 for(const stageName of ["compile","imported_audit"]){const log=F["accepted_seven/"+stageName+".log"],m=log.match(/^'([^']+)' depends on axioms:\s*\[([\s\S]*?)\]\s*$/);check("seven_whole_wrapped_axiom_log/"+stageName,!!m&&m[1]===target.endpoints[0]&&same(m[2].split(",").map(s=>s.trim()),sevenAxioms)&&!log.includes("sorryAx"));}
 check("seven_replay_exact_empty",F["accepted_seven/official_replay.log"]==="");
 const graph=j("EXACT_SOURCE_CLOSURE.json"),names=Object.keys(graph.graph),seen=new Set();
 let projectEdges=0,stdEdges=0;
 for(const m of names)for(const dep of graph.graph[m]){if(dep==="Std")stdEdges++;else{projectEdges++;check("graph_dependency/"+m+"/"+dep,names.includes(dep));}}
 check("exact52_88_5_graph",names.length===52&&projectEdges===88&&stdEdges===5&&graph.accepted_inputs===48&&graph.pending_inputs===0&&graph.new_modules===4&&graph.endpoints===4&&graph.native_stages===12);
 function visit(m,stack){if(stack.has(m))return false;if(seen.has(m))return true;const next=new Set(stack);next.add(m);for(const d of graph.graph[m]||[])if(d!=="Std"&&!visit(d,next))return false;seen.add(m);return true;}
 check("acyclic_same_dependency_graph",names.every(m=>visit(m,new Set()))&&seen.size===52);
 for(const imp of imports)check("accepted_import_graph_exact/"+imp.module,same(graph.accepted_graph[imp.module],imp.imports));
 const available=new Set(imports.map(r=>r.module)),contracts=j("TARGET_CONTRACTS.json").targets,endpoints=j("ENDPOINTS.json").endpoints;
 check("four_unique_targets_endpoints",pins.targets.length===4&&contracts.length===4&&endpoints.length===4&&new Set(pins.targets.map(t=>t.module)).size===4&&new Set(endpoints.map(t=>t.endpoint)).size===4);
 for(let k=0;k<4;k++){
  const t=pins.targets[k],ct=contracts[k],authority=pins.source_authorities[t.module],review=j(authority.file),pub=j(authority.public_file),ep=endpoints[k],src=F[t.source_file],aud=F[t.audit_file],short=t.endpoints[0].split(".").pop();
  check("target_order_source_identity/"+k,t.module===ct.module&&ep.module===t.module&&ct.endpoint===ep.endpoint&&t.endpoints[0]===ep.endpoint&&t.source_bytes===fp(src).bytes&&t.source_sha256===fp(src).sha256&&t.audit_bytes===fp(aud).bytes&&t.audit_sha256===fp(aud).sha256);
  check("genuine_source_review_schema/"+k,review.schema===1&&review.status==="PASS_UNCOMPILED"&&review.candidate.commit==="843d9f45c944cba4fdb0f9b76717e162a21fe8a8"&&review.module===t.module&&review.endpoint===ep.endpoint&&same(review.exact_source_scope,{new_modules:1,endpoints:1})&&review.native_acceptance===false&&review.static_verification.check_count===1857&&review.original_binders===17&&review.original_premises===14&&review.conclusion_implications===5);
  check("genuine_source_review_whole_pin/"+k,identity(fp(F[authority.file]),ct.review_pin)&&fp(F[authority.file]).sha256===authority.sha256&&fp(F[authority.public_file]).sha256===authority.public_sha256);
  check("full_literal_types_and_leading_lf/"+k,review.complete_source_type[0]==="\n"&&review.complete_literal_audit_type[0]==="\n"&&review.public_telescope[0]==="\n"&&review.complete_source_type===ep.literal_type&&review.complete_literal_audit_type===ep.audit_literal_type&&review.public_telescope===ep.public_telescope&&pub.complete_source_type===review.complete_source_type&&pub.complete_literal_audit_type===review.complete_literal_audit_type&&src.includes("theorem "+short+review.complete_source_type+" := by")&&aud.includes("example"+review.complete_literal_audit_type+" := by"));
  check("type_fingerprints/"+k,fp(ep.literal_type).sha256===ep.literal_type_sha256&&fp(ep.audit_literal_type).sha256===ep.audit_literal_type_sha256);
  check("restore_only_seven_current_source_boundary/"+k,review.current_accepted_boundary.seven_restore_only===true&&review.current_accepted_boundary.seven_admission==="8d7ee726bbca1c4dd3ae6cddbdaac75e507106f7"&&same(review.shared_chain_scope,{accepted_inputs:48,new_modules:4,endpoints:4,prospective_native_stages:12}));
  const srcImports=src.split("\n").filter(l=>l.startsWith("import ")).flatMap(l=>l.slice(7).trim().split(/\s+/)),auditImports=aud.split("\n").filter(l=>l.startsWith("import ")).flatMap(l=>l.slice(7).trim().split(/\s+/));
  check("target_import_order_available/"+k,same(srcImports,t.source_imports)&&same(auditImports,t.audit_imports)&&same(graph.target_graph[t.module],srcImports)&&srcImports.every(m=>available.has(m))&&!available.has(t.module));available.add(t.module);
  check("source_audit_exact_print_scope/"+k,(src.match(/^#print axioms /gm)||[]).length===(k<2?0:1)&&(aud.match(/^#print axioms /gm)||[]).length===1&&aud.includes("#print axioms "+ep.endpoint)&&!/\b(sorry|admit|native_decide)\b/.test(src));
 }
 for(const p of ["SOURCE_MANIFEST.json","BODY_BINDINGS.json"]){const m=j(p);check("manifest_exclusions/"+p,same(m.excluded,["SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"])&&m.rows.length===2799&&new Set(m.rows.map(r=>r.path)).size===2799);for(const r of m.rows)check("manifest_exact_leaf/"+p+"/"+r.path,identity(r,by.get(r.path))&&r.mode===by.get(r.path).mode&&!m.excluded.includes(r.path));}
 check("18_complete_code_hashes",req.approved_code_files.length===18&&new Set(req.approved_code_files).size===18&&same(req.approved_code_sha256,Object.fromEntries(req.approved_code_files.map(p=>[p,fp(F[p]).sha256])))&&req.approved_code_files.every(p=>pins.files[p]===fp(F[p]).sha256));
 const rt=j("runtime_manifest.json");
 check("runtime_inventory_and_binary_authority",fp(F["runtime_manifest.json"]).sha256===pins.runtime.inventory.sha256&&pins.runtime.inventory_entry_count===5145&&pins.runtime.actual_runtime_entry_count===5151&&pins.runtime.inventory_regular_file_count===4672&&rt.files.length===5145&&rt.lean_sha256===pins.runtime.compiler_sha256&&rt.checker_sha256===pins.runtime.checker_binary_sha256);
 for(const p of ["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py"])check("unchanged_helper_vs_actual_baseline/"+p,oldPins.files[p]===pins.files[p]&&by.get(p).git_blob_sha1===oldBy.get(p).git_blob_sha1);
 const requiredStrings=[
  ['first_owned_push','os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'],
  ['strict_fence3','claim["fence"] == pins.get("native_task_fence") == 3'],
  ['complete_review_scope','review.get("approved_scope") == SCOPE'],
  ['complete_review_immutable','review.get("approved_immutable_input_sha256") == immutable'],
  ['full_code_map','review.get("approved_code_sha256") == {name: files[name] for name in CODE}'],
  ['review_exact_descriptor','pins["control_review"] == {"file": "INDEPENDENT_CONTROL_REVIEW.json",'],
  ['source_review_bool_false','source_review["native_acceptance"] is False'],
  ['stop_first_failure','raise RuntimeError("Actual stage failure: " + label)'],
  ['same_object_replay','need(digest(obj) == same_hash, "Same-object replay identity changed")'],
  ['same_object_audit','need(digest(obj) == same_hash, "Same-object imported audit identity changed")'],
  ['success_census','need(len(record["targets"]) == 4 and len(record["stages"]) == 12'],
  ['fresh_object_guard','need(not obj.exists() and not obj.is_symlink(), "Refusing an existing new target object")'],
  ['no_packet_extras','actual_files == set(files) | {"gate_pins.json"}']
 ];
 for(const [name,needle]of requiredStrings)check("operative_guard/"+name,controller.includes(needle));
 check("one_native_launch_site",count(controller,"subprocess.Popen(")===1&&controller.includes('"canonical_activation": False')&&controller.includes('"old_source_compilations": 0')&&controller.includes('"old_replays": 0'));
 check("review_descriptor_and_requirements",same(pins.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:pins.files["INDEPENDENT_CONTROL_REVIEW.json"]})&&req.immutable_approval_count===2801&&req.pin_count===2802&&req.current_file_count===2803&&req.fence_snapshot===3&&req.required_approval_status==="PASS_EIGHT18_TWELFTH_FOURTEENTH_REPAIR48_SOURCE_CONTROL_REVIEW_INACTIVE");
 const wfdelta=j("CURRENT_WORKFLOW_DELTA.json"),projection=wfdelta.projection;
 check("workflow_root_only_first_attempt",workflow.includes("  contents: read\n")&&workflow.includes("  actions: read\n")&&workflow.includes("cancel-in-progress: false")&&workflow.includes("timeout-minutes: 360")&&!workflow.includes("contents: write"));
 check("mandatory_bootstrap_check_before_runtime",workflow.includes('python3 "$P196_TEN_CONTINUATIONS_PACKET/run_gate.py" "$P196_TEN_CONTINUATIONS_PACKET" "$RUNNER_TEMP/r64-eight18-twelfth-fourteenth-repair-native" --check')&&workflow.indexOf("--check")<workflow.indexOf("      - name: Restore the exact previously exported runtime"));
 check("historical_upload_label_preserved",workflow.includes("name: f86-eight18-zero-tail-"+"$"+"{{ github.run_id }}-"+"$"+"{{ github.run_attempt }}"));
 check("quoted_workflow_step_name",workflow.includes('- name: "Verify repaired TwelfthZero through FourteenthJoint: four new modules and four complete endpoints"'));
 check("projection_exact_27_members",Object.keys(projection).length===27&&Object.keys(projection).filter(p=>p.endsWith(".olean")).length===4);
 const literalProjection=workflow.match(/text_targets=(\{[\s\S]*?\n          \})/);
 check("actual_workflow_projection_dictionary",!!literalProjection&&same(JSON.parse(literalProjection[1].replace(/\bNone\b/g,"null").replace(/,\s*\}/g,"}")),projection));

 for(const t of pins.targets){const suffix=t.module.replaceAll(".","/"),label=t.module.split(".").pop(),pre="r64-eight18-twelfth-fourteenth-repair-native/";
  check("current_projection_source_audit/"+label,same(projection[pre+"lean/"+suffix+".lean"],{bytes:t.source_bytes,sha256:t.source_sha256})&&same(projection[pre+"lean/Audits/"+label+".lean"],{bytes:t.audit_bytes,sha256:t.audit_sha256})&&Object.hasOwn(projection,pre+"objects/"+suffix+".olean")&&["compile.log","official_replay.log","imported_audit.log"].every(s=>Object.hasOwn(projection,pre+"evidence/"+label+"."+s)));
 }
 check("projection_16mib_and_seal_order",workflow.replace(/\s/g,"").includes("16*1024*1024")&&workflow.indexOf('with zipfile.ZipFile(')<workflow.lastIndexOf("P196_EVIDENCE_JSON")&&workflow.includes("projected_partial_objects_are_not_accepted"));
 const cacheGroup=wfdelta.groups.find(g=>g.label==="seven_original_source_object_cache_preseed");
 check("seven_cache_fixed_bytes",wfdelta.cache_preseed.bytes===6051&&wfdelta.cache_preseed.sha256==="ad6e54a32e29621696dd0c21c35cb5ab8c1ecf503f8ef66b703251544516e64a"&&cacheGroup&&workflow.includes(cacheGroup.after));
 for(const token of ["os.O_EXCL","os.O_NOFOLLOW","os.fchmod","os.fsync","0o444","object_read(target, expected[\"bytes\"], expected[\"bytes\"])","247298e9bed1239f82a521b5c56e8f050bd7992a","a1abae0f49e75e701353fc601b1288f2aafe11b5"])check("seven_cache_exact_control/"+token,cacheGroup.after.includes(token));
 check("cache_unit_exact_whole_bytes",identity(fp(cacheGroup.after.slice(0,-cacheGroup.before.length-1)),wfdelta.cache_preseed));
 check("cache_shared_reader_regular_bounded_unlinked",workflow.includes("def object_read(path, maximum, exact=None):")&&workflow.includes("object_need(stat.S_ISREG(info.st_mode)")&&workflow.includes("data = stream.read(maximum + 1)")&&workflow.includes("object_need(len(data) == info.st_size and len(data) <= maximum"));
 check("new_cache_no_network_process_import",!/\b(?:requests|urllib|subprocess|Popen|system)\b/.test(cacheGroup.after)&&cacheGroup.after.includes("accepted_seven/Source.lean.txt")&&cacheGroup.after.includes("accepted_seven/OuterElevenTenEightEighteenZeroTwelfthSeven.olean"));
 const exportModel=j("PIN_EXPORT_DATA_MODEL.json"),omitted=Object.keys(pins.files).filter(p=>p.endsWith(".olean")).sort(),present=Object.keys(pins.files).filter(p=>!p.endsWith(".olean"));
 check("actual_translated_pin_export_census",Object.keys(pins.files).length===2802&&present.length===2796&&omitted.length===6&&same(omitted,exportModel.omitted_paths.slice().sort())&&exportModel.all_pin_rows_checked===2802&&exportModel.present_pin_rows===2796&&exportModel.omitted_pin_rows===6);
 const modeledExport=new Set(rows.filter(r=>!r.path.endsWith(".olean")).map(r=>r.path));
 for(const [p,sha]of Object.entries(pins.files))check("actual_pin_export_lookup/"+p,by.get(p)?.sha256===sha&&(p.endsWith(".olean")?!modeledExport.has(p):modeledExport.has(p)));
 check("new_targets_not_admitted",j("CURRENT_REPAIR_BINDING.json").new_native_acceptance===null&&j("READINESS.json").new_native_attempts===0&&j("FINALIZATION_CONTRACT.json").old_accepted_proof_processes===0);
 check("exact_author_report_reproduction",E.author.exact===true&&E.author.actual.check_count===11330&&E.author.actual.failed===0&&E.author.actual.whole_text_inputs===139&&E.author.actual.current_rows===2803&&same(E.author.actual,j("CURRENT_DATA_CHECKS.json")));
 for(const r of E.external_reads)check("fresh_saved_authority_read/"+r.key,r.whole===true&&(!r.current||identity(r,fp(F[r.current])))&&(!r.expected||(r.bytes===r.expected.bytes&&r.sha256===r.expected.sha256)));
 const failedChecks=checks.filter(r=>!r.passed);
 return {schema:1,status:failedChecks.length?"FAIL_INDEPENDENT_DATA":"PASS_INDEPENDENT_DATA_CONTROL_REVIEW_UNEXECUTED",check_count:checks.length,failed:failedChecks.length,checks,scope:expectedScope,limits:expectedLimits,actual_current_files:2803,current_whole_text_paths:wholePaths.length,exact_author_check_count:11330,execution:{controller:0,project_helper:0,Python_AST:0,Lean:0,replay:0,finite_model:0,original_provider:0,ref:0},qualification:"Only complete saved-byte, Git tree, string, JSON, graph and translated export-rule checks. This does not execute the candidate or admit any of its four targets."};
}
