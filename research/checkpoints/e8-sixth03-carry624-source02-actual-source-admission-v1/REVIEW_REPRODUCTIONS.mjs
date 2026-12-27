/** Static source-admission reproductions. Importing this module performs no I/O or execution.
 * The caller supplies hash helpers and the exact verified metadata/body slots from FULL_INPUT_READBACK.
 * No compiler, workflow, intake, original acquisition, opaque read or ref mutation is performed.
 */
export function buildAdmissionReview(context) {
 const {N,H,G,load,store}=context;
function(){
 const checks=load(N+"checks")||[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),pinEq=(a,b)=>a.git_blob===b.git_blob&&a.sha256===b.sha256&&a.bytes===b.bytes;
 const check=(name,ok,detail)=>{if(!ok){store(N+"checks",checks);throw Error("Input check failed: "+name);}checks.push({check:name,result:"PASS",detail});};
 const p=load(N+"plan"),o=load(N+"original_plan"),f=load(N+"freeze"),st=load(N+"staging"),dep=load(N+"dependencies"),map=load(N+"map"),tail=load(N+"tail_map"),ir=load(N+"input_root"),receipt=load(N+"receipt"),outer=load(N+"outer"),sd=load(N+"source_dependencies"),td=load(N+"target_descriptor");
 const module="P196.NeutralNineCap.EightBulkPhaseNineSixthProfile",carry="P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement",tailName="P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction",target=p.modules[module];
 const input={intake_receipt_sha256:load(N+"receipt_pin").sha256,modules_sha256:load(N+"map_pin").sha256,pairs:624,source_plan_sha256:load(N+"input_plan_pin").sha256};
 check("input-root-map-receipt-plan",pinEq(ir.actual_input.map,load(N+"map_pin"))&&pinEq(ir.actual_input.receipt,load(N+"receipt_pin"))&&pinEq(ir.actual_input.plan,load(N+"input_plan_pin")),ir.actual_input);
 check("input-root-exact-route",ir.actual_input.kind==="ACTUAL_CARRY_ON_TAIL624"&&ir.actual_input.pairs===624&&ir.excluded===module,{status:ir.status,excluded:ir.excluded});
 check("full-parent-map-count",Object.keys(tail).length===623&&Object.keys(map).length===624,{parent:623,current:624});
 for(const [name,rec] of Object.entries(tail))check("parent-record-unchanged:"+name,eq(rec,map[name]),{record_sha256:G.textPin(JSON.stringify(H.canon(rec))).sha256});
 const added=Object.keys(map).filter(x=>!(x in tail));
 check("one-already-accepted-addition",eq(added,[carry])&&!map[module],{added,excluded:module});
 check("input-receipt-map",receipt.modules_sha256===input.modules_sha256&&receipt.pairs===624&&receipt.reused_existing_pair_count===623&&receipt.accepted_target_count===1,{pairs:receipt.pairs,reused:receipt.reused_existing_pair_count,accepted:receipt.accepted_target_count});
 check("failed-master-preserved",receipt.parent_master_status==="failed"&&receipt.artifact.master_status==="failed"&&eq(receipt.artifact.accepted_target_order,[carry]),{status:receipt.parent_master_status,accepted:receipt.artifact.accepted_target_order});
 check("Carry-accepted-pair-exact",map[carry].source_sha256===ir.added_module.source.sha256&&map[carry].object_sha256===ir.added_module.object.sha256&&pinEq(ir.added_module.established_acceptance,load(N+"carry_root_pin")),{source:ir.added_module.source,object:ir.added_module.object});
 check("Carry-full-source-exact",pinEq(load(N+"pin_"+ir.added_module.source.git_blob),ir.added_module.source)&&pinEq(load(N+"carry_root").accepted_source,ir.added_module.source),ir.added_module.source);
 check("Tail-full-source-exact",pinEq(load(N+"tail_root").source,load(N+"pin_"+load(N+"tail_root").source.git_blob))&&map[tailName].source_sha256===load(N+"tail_root").source.sha256,load(N+"tail_root").source);
 check("historical-failed-Sixth-excluded",load(N+"carry_root").failed_successor.module===module&&load(N+"carry_root").failed_successor.source==="2770c3fcd05a0c40e27e5f008e7fb45f835fa6f0"&&!map[module],{failed_source:load(N+"carry_root").failed_successor.source});
 for(const [name,v] of Object.entries({freeze:f.actual_input,plan:p.native_input,staging:st.native_input,dependencies:dep.input,outer:outer.accepted_input,bindings:load(N+"input_bindings").input}))check("same-input:"+name,eq(v,input),v);
 const names=Object.keys(dep.records).sort();
 check("complete104-count-and-names",dep.count===104&&names.length===104&&eq(names,Object.keys(st.accepted_dependency_bindings).sort())&&eq(names,outer.staging.required_project_dependency_names.slice().sort())&&eq(names,p.sixth03_carry624_staging.accepted_dependency_names.slice().sort()),{count:names.length});
 check("original102-Tail-Carry",dep.original_record_count===102&&dep.accepted_tail_count===1&&dep.accepted_carry_count===1&&!!dep.records[carry]&&!!dep.records[tailName],{original:102,Tail:1,Carry:1});
 for(const name of names)check("required-full-record:"+name,eq(dep.records[name],map[name])&&eq(dep.records[name],st.accepted_dependency_bindings[name]),{record:dep.records[name]});
 check("historical103-record-count",sd.required_records_count===103&&Object.keys(sd.required_records).length===103,{count:103});
 for(const [name,rec] of Object.entries(sd.required_records))check("historical-supplier-preserved:"+name,eq(rec,dep.records[name]),{source_sha256:rec.source_sha256,object_sha256:rec.object_sha256});
 check("previous-separate-Carry-now-bound",pinEq(sd.separately_accepted_Carry.source,ir.added_module.source)&&sd.separately_accepted_Carry.object.sha256===ir.added_module.object.sha256&&sd.separately_accepted_Carry.object.bytes===ir.added_module.object.bytes,{previous_scope:"separate accepted source/object",actual_input:"Carry-on-Tail624"});
 const seen=new Set(),external=new Set();
 function visit(name){if(!name.startsWith("P196.")){external.add(name);return;}if(seen.has(name))return;check("transitive-dependency-present:"+name,!!map[name],{name});seen.add(name);for(const x of map[name].imports||[])visit(x);}
 for(const name of target.imports)visit(name);
 check("independent-transitive104-closure",eq([...seen].sort(),names)&&seen.size===104,{names:[...seen].sort(),standard_imports:[...external].sort()});
 check("no-pending-provider-union",eq(p.scope.pending_external_source_dependencies,[])&&eq(p.scope.same_cohort_imports,[])&&eq(td.scope.pending_external_source_dependencies,[])&&p.scope.actual_carry624_bound===true,{input});
 check("original-runtime-limits-exact",eq(p.runtime,o.runtime)&&eq(p.limits,o.limits),{runtime:p.runtime,limits:p.limits});
 check("historical-intake-roles-preserved",eq(p.historical_required_result_intake,o.required_result_intake)&&p.historical_Tail_native_required_result_intake.sha256==="ebb3076341e7c565131e893d14e77f4d9577433e9edb264465c7ba8bb1afcbc2",{original:p.historical_required_result_intake,Tail:p.historical_Tail_native_required_result_intake});
 check("current-intake-exact",p.required_result_intake.sha256===load(N+"input_bindings").input_helper.sha256&&p.required_result_intake.bytes===90387,{current:p.required_result_intake,historical:load(N+"input_bindings").mandatory_historical_helper});
 check("original465-evidence-count",o.evidence.length===465&&p.evidence.length===486,{original:465,current:486});
 for(const item of o.evidence)check("original-evidence-dictionary:"+item.path,eq(item,p.evidence.find(x=>x.path===item.path)),item);
 for(const item of o.support_files)check("original-support-dictionary:"+item.path,p.support_files.some(x=>x.path===item.path&&eq(item,x)),item);
 store(N+"checks",checks);store(N+"input_review",{schema:"p196.sixth03-carry624-actual-input-review.v1",input_contract:input,root:load(N+"input_root_pin"),complete624_map:load(N+"map_pin"),complete623_parent:load(N+"tail_map_pin"),all_parent_records_unchanged:true,sole_added_module:carry,required104:dep,transitive_names:[...seen].sort(),external_standard_imports:[...external].sort(),historical_evidence_records:465,original_support_records:o.support_files.length,check_count:checks.length});
 return{checks:checks.length,required_dependencies:seen.size,parent_records:623,original_evidence:465};
}

function(){
 const checks=load(N+"checks")||[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),pinEq=(a,b)=>a.git_blob===b.git_blob&&a.sha256===b.sha256&&a.bytes===b.bytes;
 const check=(name,ok,detail)=>{if(!ok){store(N+"checks",checks);throw Error("Source check failed: "+name);}checks.push({check:name,result:"PASS",detail});};
 const s=load(N+"subject"),p=load(N+"plan"),src=load(N+"source"),sp=load(N+"source_packet"),api=load(N+"source_api"),peer=load(N+"source_peer"),sc=load(N+"source_checks"),custody=load(N+"source_custody"),td=load(N+"target_descriptor"),outer=load(N+"outer"),sd=load(N+"source_dependencies");
 const module="P196.NeutralNineCap.EightBulkPhaseNineSixthProfile",carry="P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement",endpoint="NeutralNineCap.EightBulkPhaseNineSixthProfile.returning_phase_nine_upper_sixth_profile",target=p.modules[module];
 check("actual-plan-complete-pin",pinEq(load(N+"plan_pin"),s.frozen_plan),load(N+"plan_pin"));
 check("source-complete-current-pin",load(N+"source_pin").git_blob===s.source.git_blob&&load(N+"source_pin").bytes===s.source.bytes,load(N+"source_pin"));
 check("one-selected-target",eq(p.target_order,[module])&&eq(Object.keys(p.modules),[module])&&eq(td.target_order,[module])&&td.targets.length===1&&eq(outer.staging.target_order,[module]),{target:module});
 check("one-selected-endpoint",eq(target.endpoints,[endpoint])&&eq(td.targets[0].endpoints,[endpoint])&&p.target_counts.modules===1&&p.target_counts.new_endpoints===1&&p.target_counts.printed_endpoints===1&&p.scope.printed_endpoints===1,{endpoint});
 check("target-current-reviewed-source",target.sha256===load(N+"source_pin").sha256&&target.bytes===24125&&pinEq(sp.source,load(N+"source_pin"))&&pinEq(peer.source,load(N+"source_pin"))&&pinEq(td.targets[0],load(N+"source_pin")),load(N+"source_pin"));
 check("canonical-source-installation",target.path===sp.source.canonical_installation_path&&target.path===td.targets[0].path,{path:target.path});
 check("genuine-source-peer-binding",pinEq(td.current_source_review,load(N+"source_peer_pin"))&&pinEq(td.current_source_checks,load(N+"source_checks_pin"))&&pinEq(outer.staging.source_review,load(N+"source_peer_pin"))&&peer.check_count===2639&&sc.count===2639&&sc.checks.every(x=>x.status==="PASS")&&peer.blockers.length===0&&peer.source_changes_requested.length===0,{peer:load(N+"source_peer_pin"),checks:2639});
 check("source-only-no-performance-claim",custody.compiled===false&&peer.status==="PASS_SOURCE_MATHEMATICS_API_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED"&&sp.status==="SOURCE_ONLY_UNCOMPILED_PERFORMANCE_UNMEASURED",{custody:load(N+"source_custody_pin")});
 const imports=[...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 check("actual-direct-import",eq(imports,[carry])&&eq(imports,target.imports),imports);
 const options=src.split("\n").filter(x=>x.startsWith("set_option "));
 check("actual-options-unchanged",eq(options,target.options)&&eq(options,td.targets[0].options),options);
 check("raw-gate-policy-preserved",!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(src),{source:load(N+"source_pin")});
 check("one-source-print",eq(src.split("\n").filter(x=>x.startsWith("#print ")),["#print axioms returning_phase_nine_upper_sixth_profile"]),{endpoint});
 for(const d of api.current_declarations)check("complete-current-declaration:"+d.name,src.slice(d.start,d.end)===d.text&&pinEq(G.textPin(d.text),d.pin),{pin:d.pin,start:d.start,end:d.end});
 for(const d of api.complete_consumed_supplier_spans){const body=load(N+"body_"+d.source.git_blob);check("complete-supplier-span:"+d.module+":"+d.name,typeof body==="string"&&body.slice(d.start_utf16,d.end_utf16)===d.body&&pinEq(G.textPin(d.body),d.span_pin),{source:d.source,span:d.span_pin});}
 const pubType=td.targets[0].intended_types[0];
 check("exact-public-statement-slice",src.slice(pubType.start_utf16,pubType.end_utf16)===pubType.statement&&pinEq(G.textPin(pubType.statement),pubType.statement_pin)&&api.public_endpoints[0].header===pubType.source_header&&peer.public_endpoints[0].header===pubType.source_header,{endpoint,statement:pubType.statement,statement_pin:pubType.statement_pin});
 check("runtime-standard-imports-explicit",eq(sd.required_runtime_standard_imports.slice().sort(),["Lean.PrivateName","Std"])&&!load(N+"map")["Lean.PrivateName"]&&!load(N+"map").Std,{imports:sd.required_runtime_standard_imports});
 store(N+"checks",checks);
 store(N+"source_review",{schema:"p196.sixth03-carry624-actual-source-identity-review.v1",source:load(N+"source_pin"),target,source_packet:load(N+"source_packet_pin"),source_peer:load(N+"source_peer_pin"),source_custody:load(N+"source_custody_pin"),source_api:load(N+"source_api_pin"),complete_source_declarations:api.current_declarations,complete_supplier_spans:api.complete_consumed_supplier_spans,complete_supplier_sources:load(N+"supplier_readback"),public_type:pubType,source_only:true,compiled:false,new_accepted_modules:0,new_accepted_endpoints:0,check_count:checks.length});
 return{checks:checks.length,current_declarations:api.current_declarations.length,complete_supplier_spans:api.complete_consumed_supplier_spans.length};
}

function(){
 const checks=load(N+"checks")||[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const check=(name,ok,detail)=>{if(!ok){store(N+"checks",checks);throw Error("Freeze check failed: "+name);}checks.push({check:name,result:"PASS",detail});};
 const s=load(N+"subject"),p=load(N+"plan"),f=load(N+"freeze"),cr=load(N+"commit_record"),st=load(N+"staging"),ch=load(N+"changed"),outer=load(N+"outer"),pub=load(N+"publication"),files=load(N+"files_by_relative"),module=p.target_order[0];
 const get=path=>load(N+"body_"+files[path].git_blob_sha),getJSON=path=>JSON.parse(get(path));
 check("stage31-changed34",st.writes.length===31&&ch.files.length===34&&outer.staging.fresh_write_count===31,{staged:31,changed:34});
 const changedMap=Object.fromEntries(ch.files.map(x=>[x.path,x]));
 for(const write of st.writes){const saved=files["original_output/freeze/changed_files/"+write.path],changed=changedMap[write.path];check("stage-write-frozen-exact:"+write.path,!!saved&&!!changed&&write.sha256===saved.sha256&&write.bytes===saved.bytes&&write.sha256===changed.sha256&&write.bytes===changed.bytes&&write.replaced_original_sha256===null,{write,original:saved});}
 const extras=ch.files.filter(x=>!st.writes.some(y=>x.path===y.path)).map(x=>x.path).sort();
 check("three-catalog-extra-writes",eq(extras,["docs/FILE_INDEX.md","docs/catalog/files.csv","docs/catalog/summary.json"].sort()),extras);
 for(const item of ch.files){const original=files["original_output/freeze/changed_files/"+item.path],pin=load(N+"pin_"+original.git_blob_sha);check("changed-full-body:"+item.path,pin&&pin.sha256===item.sha256&&pin.bytes===item.bytes&&pin.git_blob===original.git_blob_sha,{pin,original});}
 const hist=files["original_output/freeze/changed_files/research/checkpoints/e8-prefix-certificate-recovery/evidence/sixth03_carry62401/history__SIXTH02_FAILED_SOURCE.lean"];
 check("failed-source02-preserved-as-history",hist.git_blob_sha==="2770c3fcd05a0c40e27e5f008e7fb45f835fa6f0"&&p.modules[module].sha256!==hist.sha256&&eq(ch.selected_new_source_modules,[module]),{historical:hist,current:load(N+"source_pin")});
 for(const item of outer.staging.evidence_copies){const saved=files["original_output/freeze/changed_files/"+item.path];check("prepared-evidence-copy:"+item.path,saved&&saved.sha256===item.sha256&&saved.bytes===item.bytes,{prepared:item,original:saved});}
 for(const item of outer.staging.source_control_bindings){const saved=files["original_output/freeze/changed_files/"+item.path];check("prepared-control-copy:"+item.role,saved&&saved.sha256===item.sha256&&saved.bytes===item.bytes,{prepared:item,original:saved});}
 check("prepared-frozen-plan-exact",outer.staging.proof_plan.sha256===load(N+"plan_pin").sha256&&outer.staging.proof_plan.bytes===load(N+"plan_pin").bytes&&outer.staging.source_plan_path===f.source_plan.path,{prepared:outer.staging.proof_plan,frozen:f.source_plan});
 check("source-tuple-consistent",f.source_commit===s.local_source_commit&&f.source_tree===s.local_source_tree&&cr.source_commit===f.source_commit&&cr.source_tree===f.source_tree&&cr.parent_commit===f.parent_commit&&f.parent_commit===outer.source.commit&&f.branch===cr.local_branch&&f.branch===p.branch,{freeze:f,commit:cr});
 check("freeze-control-digests",f.changed_files_sha256===load(N+"changed_pin").sha256&&f.staging_review_sha256===load(N+"staging_pin").sha256&&f.source_validation_sha256===load(N+"validation_pin").sha256&&f.source_input_plan_sha256===load(N+"plan_pin").sha256&&f.source_delta_sha256===load(N+"delta_pin").sha256,{changed:load(N+"changed_pin"),staging:load(N+"staging_pin"),validation:load(N+"validation_pin"),delta:load(N+"delta_pin")});
 const bundle=files["original_output/freeze/"+f.bundle.path];
 check("opaque-bundle-metadata",bundle&&bundle.git_blob_sha===s.bundle.git_blob&&bundle.sha256===s.bundle.sha256&&bundle.bytes===s.bundle.bytes&&f.bundle.sha256===s.bundle.sha256&&f.bundle.bytes===s.bundle.bytes&&f.bundle_base===outer.source.base_commit,{bundle:s.bundle,original:bundle,opaque_body_read:false});
 const sections=load(N+"delta").split(/(?=^diff --git )/m).filter(x=>x.startsWith("diff --git ")),deltaRows=[];
 check("source-delta34-sections",sections.length===34,{sections:sections.length});
 for(const section of sections){
  const m=section.match(/^diff --git a\/([^\n]+) b\/([^\n]+)\n/),idx=section.match(/^index ([a-f0-9]+)\.\.([a-f0-9]+)(?: (\d+))?$/m);
  check("delta-section-header:"+m?.[1],!!m&&m[1]===m[2]&&!!idx&&!!changedMap[m[1]],{path:m?.[1],index:idx?.[0]});
  const path=m[1],saved=files["original_output/freeze/changed_files/"+path];
  check("delta-new-object-prefix:"+path,saved.git_blob_sha.startsWith(idx[2]),{full_new:saved.git_blob_sha,delta_new:idx[2]});
  const fresh=section.includes("\nnew file mode 100644\n");
  if(fresh){
   let inHunk=false,newText="",noFinalNewline=false;
   for(const line of section.split("\n")){
    if(line.startsWith("@@ ")){inHunk=true;continue;}
    if(!inHunk)continue;
    if(line==="\\ No newline at end of file"){noFinalNewline=true;continue;}
    if(line.startsWith("+"))newText+=line.slice(1)+"\n";
    else if(line.startsWith("-")||line.startsWith(" "))throw Error("Unexpected context in full new-file delta "+path);
   }
   if(noFinalNewline)newText=newText.slice(0,-1);
   check("delta-full-new-file:"+path,newText===load(N+"body_"+saved.git_blob_sha),{new_file:true,pin:G.textPin(newText)});
  }else check("only-catalog-existing-delta:"+path,extras.includes(path)&&idx[3]==="100644",{path,mode:idx[3]});
  deltaRows.push({path,new_file:fresh,old_object_prefix:idx[1],new_object_prefix:idx[2],actual_new:{git_blob:saved.git_blob_sha,sha256:saved.sha256,bytes:saved.bytes}});
 }
 check("delta31-new-three-maintenance",deltaRows.filter(x=>x.new_file).length===31&&deltaRows.filter(x=>!x.new_file).length===3,{new_files:31,maintenance:3});
 const intent=getJSON("original_output/freeze/COMMIT_INTENT.json");
 check("commit-intent-exact",intent.tree===f.source_tree&&intent.parent===f.parent_commit&&intent.local_branch===f.branch&&eq(intent.source_plan,f.source_plan)&&eq(intent.source_validation,load(N+"validation"))&&intent.changed_files_sha256===f.changed_files_sha256&&intent.new_acceptance_claimed===false,intent);
 const observations=[];
 for(const path of load(N+"frozen_observation_paths").filter(x=>x.endsWith(".json"))){
  const rec=getJSON(path);if(!("exit_code" in rec))continue;
  check("saved-freeze-action-pass:"+path,rec.exit_code===0&&rec.status==="PASS",{exit_code:rec.exit_code,status:rec.status,argv:rec.argv});
  for(const channel of ["stdout.log","stderr.log"]){const q=path.slice(0,-5)+"."+channel;if(files[q]&&load(N+"body_"+files[q].git_blob_sha)!==undefined&&rec[channel])check("saved-action-log-binding:"+q,files[q].sha256===rec[channel].sha256&&files[q].bytes===rec[channel].bytes,{record:rec[channel],original:files[q]});}
  observations.push({path,pin:load(N+"pin_"+files[path].git_blob_sha),record:rec});
 }
 check("bundle-heads-exact",get("original_output/evidence/freeze-new-bundle-heads.stdout.log").trim()===f.source_commit+" refs/heads/"+f.branch,{source_commit:f.source_commit,branch:f.branch});
 const verifyOut=get("original_output/evidence/freeze-new-bundle-verify.stdout.log");
 check("bundle-prerequisite-and-head-observed",verifyOut.includes(f.source_commit+" refs/heads/"+f.branch)&&verifyOut.includes(f.bundle_base)&&verifyOut.includes("hash algorithm: sha1"),{stdout:verifyOut,body_read:false});
 check("saved-source-head-tree-parent",get("original_output/evidence/freeze-final-source-head.stdout.log").trim()===f.source_commit&&get("original_output/evidence/freeze-final-source-tree.stdout.log").trim()===f.source_tree&&get("original_output/evidence/freeze-new-parent.stdout.log").trim()===f.parent_commit,{local_only:true});
 check("saved-final-clean-and-tools",get("original_output/evidence/freeze-final-source-clean.stdout.log").trim()===""&&get("original_output/evidence/freeze-tools-diff.stdout.log").trim()===""&&get("original_output/evidence/freeze-tools-tree.stdout.log").trim()===outer.staging.tools_tree,{tools_tree:outer.staging.tools_tree});
 check("freeze-one-source-zero-proof",f.target_count===1&&f.proof_modules===1&&f.literal_modules===0&&f.printed_endpoints===1&&f.required_project_dependencies===104&&f.all_new_targets_uncompiled===true&&f.new_acceptance_claimed===false&&f.compiler_invocations===0&&f.checker_invocations===0&&f.predicate_or_graph_queries===0&&f.original_intake_main_invocations===0&&f.remote_ref_mutations===0,{status:f.status});
 check("staging-zero-proof",st.all_new_targets_uncompiled===true&&st.compiler_invoked===false&&st.checker_invoked===false&&st.intake_main_invoked===false&&st.predicate_evaluated===false&&st.new_acceptance_claimed===false&&st.all_accepted_source_files_preserved===true,{status:st.status});
 const val=load(N+"validation");check("maintenance-zero-proof",val.builds===0&&val.replays===0&&val.axiom_audits===0&&val.printed_endpoints===0&&val.selected_proof_modules===0&&val.maintenance_tests==="REUSED_ORIGINAL104_PASS_UNCHANGED_TOOLS",val);
 const up=load(N+"upload");check("actual-upload-success-source-only",["RESTORE_OUTCOME","PREPARE_OUTCOME","FREEZE_OUTCOME","ARCHIVE_OUTCOME"].every(k=>up[k]==="success")&&up.FALLBACK_OUTCOME==="skipped"&&up.original_accepted_proofs_retried===false&&up.proof_actions===0&&up.new_acceptance_claimed===false&&up.new_targets_uncompiled===true&&up.original_intake_main_calls===0&&up.runtime_downloads===0,up);
 check("publication-producer-collector-match",pub.original_head.startsWith(s.producer.head_prefix)&&pub.original_run===s.producer.run_id&&pub.original_job===s.producer.job_id&&pub.original_attempt===1&&pub.publisher_commit===s.collector.head&&pub.publisher_run===s.collector.run_id&&pub.output_tree===s.output_tree,{producer:pub.original_head,collector:pub.publisher_commit});
 check("publication-zero-proof-refs",pub.proof_calls===0&&pub.intake_calls===0&&pub.source_helper_calls===0&&pub.ref_writes===0&&pub.commit_writes===0&&pub.metadata_only===true,{proof_calls:0,intake_calls:0,source_helper_calls:0,ref_writes:0,commit_writes:0});
 check("upload-binds-same-original",pub.artifacts.some(x=>String(x.artifact_id)===up.ACTUAL_ARTIFACT_ID&&x.sha256===up.ACTUAL_ARTIFACT_DIGEST),{id:up.ACTUAL_ARTIFACT_ID,digest:up.ACTUAL_ARTIFACT_DIGEST});
 check("no-Sixth-native-object",!Object.values(files).some(x=>x.relative.endsWith("EightBulkPhaseNineSixthProfile.olean")),{selected_target_has_native_object:false});
 store(N+"checks",checks);store(N+"freeze_review",{schema:"p196.sixth03-carry624-actual-freeze-review.v1",subject:s,freeze:f,commit_record:cr,intent,source_delta:load(N+"delta_pin"),complete_delta_files:deltaRows,changed_files:ch,staging:load(N+"staging_pin"),prepared_outer:load(N+"outer_pin"),prepared_driver:load(N+"driver_pin"),complete_saved_actions:observations,zero_proof:true,no_remote_local_source_reads:true,no_opaque_reads:true,check_count:checks.length});
 return{checks:checks.length,delta_files:deltaRows.length,new_files:31,maintenance_files:3,saved_actions:observations.length};
}

function(){
 const checks=load(N+"checks")||[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const check=(name,ok,detail)=>{if(!ok){store(N+"checks",checks);throw Error("Tree check failed: "+name);}checks.push({check:name,result:"PASS",detail});};
 const s=load(N+"subject"),pub=load(N+"publication"),whole=load(N+"whole"),prefix=s.prefix,entries=Object.fromEntries(whole.entries.map(e=>[e.path,e]));
 check("original-whole-audit-authority",whole.status==="PASS"&&whole.check_count===4165&&whole.checks.length===4165&&whole.checks.every(x=>x.pass===true)&&whole.failures.length===0&&whole.tree===s.output_tree&&whole.predicted_tree===s.output_tree,{pin:load(N+"whole_pin"),check_count:whole.check_count,checks_reused:true});
 check("original381-complete-files",pub.files.length===381&&pub.complete_member_count===381&&whole.entries.length===381&&whole.additions.length===381&&whole.reused.length===0,{files:381});
 check("original-output-no-overwrites",whole.overwrites===0&&whole.deletions===0&&whole.opaque_reads===0,{overwrites:0,deletions:0,opaque_reads:0});
 const paths=new Set(),trie={children:{}};
 for(const file of pub.files){
  check("published-file-binding:"+file.path,!paths.has(file.path)&&file.path.startsWith(prefix+"/")&&entries[file.path]?.sha===file.git_blob_sha&&entries[file.path]?.bytes===file.bytes&&entries[file.path]?.type==="blob"&&entries[file.path]?.mode==="100644",{publication:file,audit:entries[file.path]});paths.add(file.path);
  const seg=file.path.slice(prefix.length+1).split("/");let at=trie;
  for(let i=0;i<seg.length;i++){const name=seg[i];if(i===seg.length-1){if(at.children[name])throw Error("Duplicate original leaf");at.children[name]={leaf:{path:name,mode:"100644",type:"blob",sha:file.git_blob_sha}};}else at=at.children[name]||(at.children[name]={children:{}});}
 }
 const derivedNodes=[];
 function derive(node,path){const out=[];for(const [name,child] of Object.entries(node.children)){if(child.leaf)out.push(child.leaf);else out.push({path:name,mode:"040000",type:"tree",sha:derive(child,path+"/"+name)});}const sha=G.treeHash(out);derivedNodes.push({path,sha,entries:out});return sha;}
 const derivedSubtree=derive(trie,prefix);
 check("independent381-subtree-derivation",derivedSubtree===s.subtree,{computed:derivedSubtree,expected:s.subtree,nodes:derivedNodes.length});
 const normalized=x=>x.map(e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha})).sort((a,b)=>a.path.localeCompare(b.path));
 for(const node of whole.complete_nodes){
  check("saved-complete-node-canonical:"+node.path,node.expected_sha===node.actual_sha&&G.treeHash(node.actual_entries)===node.actual_sha&&eq(normalized(node.expected_entries),normalized(node.actual_entries)),{path:node.path,sha:node.actual_sha,entry_count:node.actual_entries.length});
  const direct=derivedNodes.find(x=>x.path===node.path);
  if(direct)check("derived-node-matches-saved:"+node.path,direct.sha===node.actual_sha&&eq(normalized(direct.entries),normalized(node.actual_entries)),{path:node.path,sha:node.actual_sha});
 }
 for(const link of load(N+"fresh_prefix_chain"))check("fresh-output-prefix-node:"+link.component,link.node.canonical_exact===true&&link.node.complete===true&&link.entry.type==="tree",{sha:link.node.sha,component:link.component,entry:link.entry});
 check("fresh-subtree-root",load(N+"fresh_subtree_root").sha===s.subtree&&load(N+"fresh_subtree_root").canonical_exact===true,{sha:s.subtree});
 const bindings=load(N+"producer_control_bindings"),outer=load(N+"outer"),pkt=load(N+"prepare_packet");
 for(const b of bindings)check("fresh-producer-runtime-binding:"+b.path,b.exists===true&&b.type==="blob"&&b.mode==="100644",{path:b.path,sha:b.sha,bytes:b.size,chain:b.chain});
 const findPath=path=>bindings.find(b=>b.path===path);
 check("producer-driver-is-executed-saved-driver",findPath(outer.runner.path).sha===load(N+"driver_pin").git_blob&&findPath(outer.runner.path).size===load(N+"driver_pin").bytes,{driver:load(N+"driver_pin")});
 check("producer-proof-plan-is-frozen-plan",findPath(outer.staging.proof_plan.path).sha===load(N+"plan_pin").git_blob&&findPath(outer.staging.proof_plan.path).size===load(N+"plan_pin").bytes,{plan:load(N+"plan_pin")});
 check("producer-prepared-source-is-frozen-source",findPath(outer.staging.input_checkpoint_prefix+"/bundle/source/P196/NeutralNineCap/EightBulkPhaseNineSixthProfile.lean").sha===load(N+"source_pin").git_blob,{source:load(N+"source_pin")});
 check("producer-descriptor-is-frozen-descriptor",findPath(outer.staging.input_checkpoint_prefix+"/bundle/specification/SIXTH03_TARGET_DESCRIPTOR.json").sha===load(N+"target_descriptor_pin").git_blob,{descriptor:load(N+"target_descriptor_pin")});
 check("producer-source-author-packet-scope",pkt.scope.target_count===1&&pkt.scope.printed_endpoints===1&&pkt.scope.complete_accepted_records===104&&pkt.scope.accepted_Carry_is_input_only===true&&pkt.scope.accepted_Carry_compilation===false&&pkt.scope.accepted_Carry_replay===false&&pkt.scope.failed_Sixth02_not_admitted===true&&pkt.compiled===false&&pkt.new_accepted_endpoints===0,{packet:load(N+"prepare_packet_pin"),scope:pkt.scope});
 store(N+"checks",checks);store(N+"tree_review",{schema:"p196.sixth03-carry624-actual-source-original-tree-review.v1",subject:s,root_whole_audit:load(N+"whole_pin"),root_whole_checks_reused:4165,complete_original_files:pub.files,whole_original_bindings:whole.entries,computed_original_subtree:derivedSubtree,complete_derived_subtree_nodes:derivedNodes,saved_complete_node_count:whole.complete_nodes.length,fresh_prefix_chain:load(N+"fresh_prefix_chain"),fresh_subtree_root:load(N+"fresh_subtree_root"),producer_commit_metadata:load(N+"producer_commit_metadata"),producer_control_bindings:bindings,source_preparation_packet:load(N+"prepare_packet_pin"),opaque_body_reads:0,remote_local_source_commit_or_tree_reads:0,check_count:checks.length});
 return{checks:checks.length,files:381,derived_subtree_nodes:derivedNodes.length,saved_full_nodes:whole.complete_nodes.length,fresh_prefix_nodes:5,prepared_bindings:bindings.length};
}
 return {verifyInputs,verifySource,verifyFreeze,verifyTree};
}
