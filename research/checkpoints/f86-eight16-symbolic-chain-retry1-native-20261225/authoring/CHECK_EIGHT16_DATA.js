
function checkEight16Data(ctx, phase="final") {
 const {packet:p,baselineRows,baselineBodies:b,sourceBodies:s,sourceReview:r,hash:H}=ctx;
 const checks=[],add=(id,ok,detail=null)=>checks.push({id,passed:!!ok,...(detail===null?{}:{detail})}),j=n=>JSON.parse(p[n].content),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 add("hash_sha256_empty",H("").sha256==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
 add("hash_sha256_abc",H("abc").sha256==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
 for(const row of baselineRows) {
  const sameAtOriginal=p[row.path]?.git_blob_sha1===row.git_blob_sha1;
  const path=sameAtOriginal?row.path:"prior/eight18_accepted/"+row.path,q=p[path];
  add("baseline_preserved:"+row.path,!!q&&q.sha256===row.sha256&&q.bytes===row.bytes&&q.git_blob_sha1===row.git_blob_sha1&&q.mode===row.git_mode);
 }
 const binding=JSON.parse(s["INDEPENDENT_BINDINGS.json"].content);
 add("source_review_status",r.schema===1&&r.status==="PASS_UNCOMPILED"&&r.candidate.commit==="54a57cea712ce712974982d01094af3a2ae992a7");
 add("source_review1268",r.static_verification.check_count===1268&&r.static_verification.failed===0&&r.static_verification.passed===1268);
 add("genuine_companion_schema",binding.schema===1&&binding.status==="COMPLETE_INDEPENDENT_SOURCE_BINDINGS_UNCOMPILED"&&same(binding.candidate,r.candidate));
 add("genuine_companion_scope",binding.total_files===74&&binding.total_bytes===1810409&&binding.independent_checks.length===1268&&binding.independent_checks.every(x=>x.passed===true));
 add("genuine_companion_no_execution",Object.values(binding.no_evaluation).every(x=>x===0));
 for(const row of binding.current_packet_files) {
  const q=p["current_source/"+row.path];add("current_source_complete:"+row.path,!!q&&q.bytes===row.bytes&&q.sha256===row.sha256&&q.git_blob_sha1===row.git_blob_sha1&&q.mode===row.mode&&H(q.content).sha256===row.sha256);
 }
 const sourceName="sources/OuterElevenTenEightFourNineSixteen.lean.txt",auditName="audits/OuterElevenTenEightFourNineSixteen.lean.txt";
 add("source_alias_exact",p[sourceName].content===s["draft/OuterElevenTenEightFourNineSixteen.lean.txt"].content);
 add("audit_alias_exact",p[auditName].content===s["draft/FullTypeAudit.lean.txt"].content);
 const src=p[sourceName].content,aud=p[auditName].content,pub=j("current_source/PUBLIC_TYPES.json"),ep=j("ENDPOINTS.json").endpoints[0];
 const marker="theorem "+r.endpoint.split(".").at(-1),literal=src.split(marker)[1].split(" := by")[0],al=aud.split("\nexample")[1].split(" :=")[0];
 let predicate=src.split("def SixteenTenthSupport (w q : Nat) : Prop :=\n")[1].split("\n\n")[0].trim();
 predicate=predicate.replace(/\bw\b/g,"columnSum d L 10").replace(/\bq\b/g,"Q (columnSum d L) L 9");
 const expanded=literal.replace("SixteenTenthSupport (columnSum d L 10) (Q (columnSum d L) L 9)","("+predicate+")");
 add("source_type_exact",literal===r.full_type&&literal===r.source_public_type&&literal===r.complete_source_type&&literal==="\n"+pub.full_type&&literal===ep.literal_type&&H(literal).sha256===ep.literal_type_sha256);
 add("expanded_audit_exact",al===expanded&&al===r.full_literal_type&&al===r.expanded_literal_audit_type&&al===r.complete_literal_audit_type&&al==="\n"+pub.full_literal_type&&al===ep.audit_literal_type&&H(al).sha256===ep.audit_literal_type_sha256);
 add("public_telescope_exact",r.public_telescope==="\n"+pub.public_telescope&&literal.startsWith(r.public_telescope));
 add("original17_14_no_new_premises",r.original_binders===17&&r.original_premises===14&&pub.new_premises.length===0&&pub.branch_conditions_as_conclusion_implications===5);
 add("exact12pairs",same(r.literal_pairs,[[9,10],[9,11],[11,14],[12,14],[13,14],[14,14],[14,15],[15,15],[16,15],[16,16],[17,16],[18,16]])&&same(pub.support_pairs,r.literal_pairs));
 add("full_audit_text",r.full_audit_text===aud);
 add("only_accepted_direct_import",src.match(/^import (.+)$/m)[1]==="P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineNext");
 const mi=j("accepted_imports.json"),oldmi=JSON.parse(b["accepted_imports.json"].content),sourceMi=j("current_source/authority/ACCEPTED_INPUTS43.json");
 add("original43_records_providers_unchanged",mi.imports.length===43&&same(mi.imports,oldmi.imports)&&same(mi.providers,oldmi.providers));
 for(const k of Object.keys(oldmi))if(k!=="purpose")add("manifest_field_exact:"+k,same(mi[k],oldmi[k]));
 add("source43_originalrecords_exact",same(mi.imports,sourceMi.imports)&&same(mi.providers,sourceMi.providers));
 const graph=j("EXACT_SOURCE_CLOSURE.json"),sg=j("current_source/EXACT_SOURCE_CLOSURE.json"),g={...graph.accepted_graph,...graph.target_graph};
 add("exact43plus1graph",graph.accepted_inputs===43&&graph.total_nodes===44&&graph.project_edges===80&&graph.standard_edges===5&&same(graph.graph,g)&&Object.keys(g).length===44&&Object.keys(graph.target_graph).length===1);
 add("current_source_graph_binding",graph.source_candidate_commit===r.candidate.commit&&graph.source_graph_sha256===p["current_source/EXACT_SOURCE_CLOSURE.json"].sha256&&sg.new_root===r.module&&sg.source_nodes===44&&sg.pending_inputs===0);
 let visited=new Set(),active=new Set(),acyclic=true;function visit(n){if(n==="Std")return;if(active.has(n)||!g[n]){acyclic=false;return;}if(visited.has(n))return;active.add(n);g[n].forEach(visit);active.delete(n);visited.add(n);}
 visit(r.module);add("source_graph_reachable_acyclic",acyclic&&visited.size===44);
 add("source_graph_edge_count",Object.values(g).flat().filter(x=>x!=="Std").length===80&&Object.values(g).flat().filter(x=>x==="Std").length===5);
 const controller=p["run_gate.py"].content,wf=p["WORKFLOW.yml"].content;
 for(const file of ["CONTROLLER_DELTA.json","WORKFLOW_DELTA.json"]){const d=j(file),cur=p[file==="CONTROLLER_DELTA.json"?"run_gate.py":"WORKFLOW.yml"].content;let v=cur;for(const group of [...d.groups].reverse()){const cnt=v.split(group.after).length-1;add(file+":"+group.label+":inverse_occurrences",cnt===group.occurrences);v=v.split(group.after).join(group.before);}add(file+":whole_inverse",v===b[file==="CONTROLLER_DELTA.json"?"run_gate.py":"WORKFLOW.yml"].content);}
 const stages=j("CODE_REUSE.json"),oldController=b["run_gate.py"].content;
 add("exact_native3921",ctx.nativeStage.length===3921&&H(ctx.nativeStage).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4"&&controller.includes(ctx.nativeStage));
 add("restoration_byte_exact",controller.slice(controller.indexOf("def bind_restored"),controller.indexOf("def main()"))===oldController.slice(oldController.indexOf("def bind_restored"),oldController.indexOf("def main()")));
 const oldMain=oldController.slice(oldController.indexOf("def main()")),newMain=controller.slice(controller.indexOf("def main()"));
 add("main_only_descriptive_change",newMain.replace("Eight16 incoming/tenth consumer","Eight18 tail consumer")===oldMain);
 for(const n of ["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","runtime_manifest.json"])add("helper_runtime_exact:"+n,p[n].sha256===b[n].sha256&&p[n].bytes===b[n].bytes&&p[n].git_blob_sha1===b[n].git_blob_sha1);
 add("whole_root_postcheck_failure_propagation",controller.includes('result["restored_objects"]["status"] != "passed"')&&controller.includes('result["status"] = "failed"'));
 add("no_old_targets_executed",controller.includes("for target in targets:")&&ctx.pins.targets.length===1&&ctx.pins.targets[0].module===r.module);
 const cr=j("transport/review/INDEPENDENT_SOURCE_CACHE_REVIEW.json"),pre=p["transport/CACHE_PRESEED.py.txt"].content,orig=p["transport/proposal/PROPOSED_PRESEED.py.txt"].content;
 add("genuine101cacheunit",cr.status==="PASS_AUTHENTICATED_CACHE_TRANSPORT_UNIT_REVIEW_UNEXECUTED"&&cr.independent_data_checks.count===101&&cr.independent_data_checks.all_passed===true&&p["transport/review/INDEPENDENT_SOURCE_CACHE_REVIEW.json"].sha256==="96b6948b8c582fa8bf3be560051fa613403716d45041130739560a51e74a5656");
 add("exact_cache_unit_inverse",cr.complete_preseed_source===orig&&pre===orig.replace("'r64-eight18-tenth-native-cache'","'r64-eight16-native-cache'"));
 add("cache_descriptor_unchanged",same(cr.selected_original_descriptor,mi.imports.find(x=>x.module.endsWith("OuterElevenTenEightFourNineNext")).source));
 const retained=p["current_source/reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenTenEightFourNineNext.lean.txt"];
 add("cache_full_source_identity",retained.bytes===51474&&retained.sha256==="3958670674a0c3f9eaa7baebaed5c886ff5e1d3f4843d21acdee75f3c739021c"&&retained.git_blob_sha1==="cfff4b3829f52c193e4c6aa75afda36370579381"&&cr.selected_original_descriptor.original_mode===null);
 const block="          python3 - <<'P196_EIGHT49_CACHE_PRESEED'\n"+pre.split("\n").slice(0,-1).map(x=>"          "+x+"\n").join("")+"          P196_EIGHT49_CACHE_PRESEED\n";
 add("exact_cache_script_in_workflow",wf.split(block).length-1===1&&wf.indexOf(block)>wf.indexOf(" --check\n")&&wf.indexOf(block)<wf.indexOf("      - name: Restore the exact previously exported runtime"));
 add("cache_failclosed_creation",pre.includes("any(cache_root.iterdir())")&&pre.includes("target.open('xb')")&&pre.includes("target.chmod(0o444)")&&pre.includes("actual != raw"));
 add("mandatory_bootstrap_before_runtime",wf.indexOf("--check")<wf.indexOf("actions/artifacts/17786433755/zip")&&wf.indexOf("ast.parse(")<wf.indexOf("--check"));
 add("outer90_resource_scope",wf.includes("timeout-minutes: 90")&&same(ctx.pins.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864}));
 add("route_exact",wf.includes("branches: [research/f86-eight16-actual-incoming-tenth-native-20261225]")&&ctx.pins.proposed_workflow===".github/workflows/research-f86-eight16-actual-incoming-tenth-native-20261225.yml");
 const projection=j("ORIGINAL_BYTE_PROJECTION.json");add("current_projection_workflow",projection.workflow.sha256===p["WORKFLOW.yml"].sha256&&projection.workflow.bytes===p["WORKFLOW.yml"].bytes);add("current_projection_source_audit",projection.source.sha256===p[sourceName].sha256&&projection.source.bytes===p[sourceName].bytes&&projection.source.git_blob_sha1===p[sourceName].git_blob_sha1&&projection.audit.sha256===p[auditName].sha256&&projection.audit.bytes===p[auditName].bytes&&projection.audit.git_blob_sha1===p[auditName].git_blob_sha1);add("current_projected_file_pins",same(projection.selected_files["r64-eight16-native/lean/P196/Actual196NongrowthAdjacency/OuterElevenTenEightFourNineSixteen.lean"],{bytes:p[sourceName].bytes,sha256:p[sourceName].sha256})&&same(projection.selected_files["r64-eight16-native/lean/Audits/OuterElevenTenEightFourNineSixteen.lean"],{bytes:p[auditName].bytes,sha256:p[auditName].sha256}));
 add("disabled_current43_scope",ctx.pins.enabled===false&&same(ctx.pins.new_scope,{accepted_inputs:43,new_modules:1,new_endpoints:1,native_stages:3})&&ctx.pins.activation_blockers.length===2);
 add("exact_descriptor_twofields",same(Object.keys(ctx.pins.control_review).sort(),["file","sha256"]));
 add("current_claim_f1",j("ACTUAL_NATIVE_CLAIM.json").task.taskId==="p196-r64-eight16-native-43-1-1"&&j("ACTUAL_NATIVE_CLAIM.json").task.fence===1&&ctx.pins.native_task_fence===1);
 add("strict_claim_pins_equality",controller.includes('claim["fence"] == pins.get("native_task_fence")'));
 if(phase==="final") {
  const pins=j("gate_pins.json"),names=Object.keys(p).sort(),expected=names.filter(n=>n!=="gate_pins.json");
  add("complete_pin_keyset",same(Object.keys(pins.files).sort(),expected));
  for(const n of expected)add("final_pin:"+n,pins.files[n]===p[n].sha256);
  add("operative_closure_descriptor",same(pins.closure,{file:"accepted_imports.json",sha256:p["accepted_imports.json"].sha256,expected_import_count:43}));
  add("operative_control_descriptor",same(pins.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:p["INDEPENDENT_CONTROL_REVIEW.json"].sha256}));
  for(const name of ["SOURCE_MANIFEST.json","BODY_BINDINGS.json"]){const map=j(name),excluded=new Set(map.excludes);add(name+":complete_keys",same(map.files.map(x=>x.path).sort(),names.filter(x=>!excluded.has(x))));for(const row of map.files)add(name+":"+row.path,p[row.path].bytes===row.bytes&&p[row.path].sha256===row.sha256&&p[row.path].git_blob_sha1===row.git_blob_sha1&&p[row.path].mode===row.mode);}
 }
 return {schema:1,status:checks.every(x=>x.passed)?"PASS":"FAIL",phase,check_count:checks.length,passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed),checks,execution:{data_only_javascript:true,Python_AST:0,controller:0,helper:0,Lean:0,model:0,provider_original:0,ref_actions:0}};
}
