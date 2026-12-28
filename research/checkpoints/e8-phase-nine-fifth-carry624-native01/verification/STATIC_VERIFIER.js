function verifyFifthNative01(B,H,G){
 const checks=[],canon=x=>JSON.stringify(H.canon(x)),same=(a,b)=>canon(a)===canon(b),pinCache=new Map();
 function ck(id,pass,detail){checks.push({id,pass:!!pass,...(pass||detail===undefined?{}:{detail})});}
 function eq(id,a,b){ck(id,same(a,b),{actual:a,expected:b});}
 function body(role){const r=B.files.find(x=>x.role===role);if(!r||typeof r.text!=="string")throw Error("Missing complete ordinary "+role);return r.text;}
 function record(role){const r=B.files.find(x=>x.role===role);if(!r)throw Error("Missing record "+role);return r;}
 function json(role){return JSON.parse(body(role));}
 function hash(s){if(!pinCache.has(s))pinCache.set(s,G.textPin(s));return pinCache.get(s);}
 function p3(p){return{git_blob:p.git_blob,sha256:p.sha256,bytes:p.bytes};}
 function pin(id,s,p){eq(id,hash(s),p3(p));}
 for(const f of B.files)pin("full_ordinary."+f.role,f.text,f.pin);
 eq("files.unique_paths",new Set(B.files.map(f=>f.path)).size,B.files.length);
 const C=B.config,O=json("current_outer"),BO=json("baseline_outer"),W=body("current_wrapper"),BW=body("baseline_wrapper"),WF=body("current_workflow"),BWF=body("baseline_workflow"),A=json("source_root_admission"),F=json("source_freeze"),P=json("proof_plan"),BP=json("baseline_packet"),INV=json("inverse"),API=json("api"),R=json("required104_historical"),N=json("current_required104"),M=json("input_map"),ST=json("source_staging"),SA=json("source_api"),D=json("source_descriptor").targets[0],SC=json("source_contract"),RC=json("runtime_consumers");
 eq("parent.fixed",C.fixed_parent,{commit:"140372f457960cd2412348b3154efc1cf9595280",tree:"14d6952581cbe2271ffe815d95953ef661e574ff"});
 eq("baseline.actual_native",C.baseline_execution,{head:"0dee579d163d21e6ef60b6fa015dbfbff981211e",tree:"46352dc317f8ad3955dcaf6c4ba489a8b091bc35",run:52173257909,job:161333094714,attempt:1,conclusion:"success"});
 const NR=json("baseline_native_genuine");eq("baseline.native_report",NR.subject.native,{head:C.baseline_execution.head,run:C.baseline_execution.run,job:C.baseline_execution.job,attempt:1,conclusion:"success"});
 eq("baseline.three_zero_exits",NR.kernel_result.all_three_exit_codes,[0,0,0]);
 eq("baseline.execution_commit",B.baseline_commit.sha,C.baseline_execution.head);eq("baseline.execution_tree",B.baseline_commit.tree.sha,C.baseline_execution.tree);
 const BC=json("baseline_bindings");eq("baseline.fresh_bindings_failures",BC.failed,[]);eq("baseline.actual_control_count",BC.baseline.length,7);eq("parent.inherited_runtime_count",BC.inherited.length,89);
 for(const r of BC.baseline)eq("baseline.entry."+r.path,[r.entry.mode,r.entry.type,r.entry.sha,r.entry.size],["100644","blob",r.pin.git_blob,r.pin.bytes]);
 for(const [sha,t]of Object.entries(BC.fresh_complete_nodes)){eq("baseline.tree_hash."+sha,G.treeHash(t.tree),sha);ck("baseline.tree_complete."+sha,t.truncated===false);}
 function applyText(d,before,after,id){pin(id+".baseline",before,d.before);pin(id+".current",after,d.after);eq(id+".complete_before",before,d.complete_before);eq(id+".complete_after",after,d.complete_after);let s=before;
  for(const [i,g]of d.groups.entries()){pin(id+".step_before."+i,s,g.before_full);const at=[];for(let x=0;(x=s.indexOf(g.before,x))>=0;x+=g.before.length)at.push(x);eq(id+".all_before_positions."+i,at,g.before_positions_utf16);eq(id+".occurrence_count."+i,at.length,g.occurrences);s=s.split(g.before).join(g.after);pin(id+".step_after."+i,s,g.after_full);eq(id+".after_replacement_positions."+i,g.after_positions_utf16,at.map((x,j)=>x+j*(g.after.length-g.before.length)));}
  eq(id+".complete_forward",s,after);for(const [i,g]of [...d.groups].reverse().entries()){for(const at of [...g.after_positions_utf16].reverse()){eq(id+".reverse_slice."+i+"."+at,s.slice(at,at+g.after.length),g.after);s=s.slice(0,at)+g.before+s.slice(at+g.after.length);}pin(id+".reverse_full."+i,s,g.before_full);}eq(id+".complete_reverse",s,before);
 }
 applyText(INV.wrapper,BW,W,"wrapper.inverse");applyText(INV.workflow,BWF,WF,"workflow.inverse");
 eq("wrapper.literal_groups",INV.wrapper.group_count,3);eq("wrapper.literal_regions",INV.wrapper.region_count,3);eq("workflow.literal_groups",INV.workflow.group_count,8);eq("workflow.literal_regions",INV.workflow.region_count,45);
 const wantedRoots=["branch","helpers","proof","schema","scope","workflow_path","wrapper","cohort_id"].sort();eq("outer.root_set",INV.outer_plan.roots.map(x=>x.key).sort(),wantedRoots);
 let forward=JSON.parse(body("baseline_outer")),reverse=JSON.parse(body("current_outer"));for(const r of INV.outer_plan.roots){eq("outer.before."+r.key,forward[r.key],r.before);eq("outer.after."+r.key,reverse[r.key],r.after);forward[r.key]=r.after;reverse[r.key]=r.before;}
 eq("outer.complete_forward",forward,O);eq("outer.complete_reverse",reverse,BO);eq("outer.exact_current_bytes",JSON.stringify(forward,null,2)+"\n",body("current_outer"));
 pin("outer.baseline_source",body("baseline_outer"),INV.outer_plan.baseline);pin("outer.current_source",body("current_outer"),INV.outer_plan.current);
 const stableRoots=["accepted_input","binding_status","intake_transport","limits","pending_bindings","repository","runtime_artifact"];for(const k of stableRoots)eq("outer.unchanged."+k,O[k],BO[k]);
 const renamed=JSON.parse(JSON.stringify(BO.helpers));for(const h of Object.values(renamed))if(h.path.startsWith(BP.deployment.control_directory+"/"))h.path=C.control_directory+h.path.slice(BP.deployment.control_directory.length);eq("helpers.path_only",O.helpers,renamed);
 const roles={packer:"current_packer",restore:"current_output_transport",assembler:"current_assembler",diagnostic:"current_diagnostic"};
 for(const x of INV.helpers_wholly_unchanged){eq("helper.same_pin."+x.role,x.baseline,x.current);pin("helper.whole."+x.role,body(roles[x.role]),x.current);}
 eq("wrapper.target_order",JSON.parse(W.match(/TARGET_ORDER = (\[[\s\S]*?\n\])/)[1]),[C.target]);
 eq("wrapper.input_contract",JSON.parse(W.match(/CROP_INPUT = (\{[\s\S]*?\n\})/)[1]),O.accepted_input);
 ck("wrapper.fixed_schema",W.includes('p["schema"] == "e8-hosted-native-fixed-carry624-phase-nine-fifth-wrapper-plan-v1"'));
 ck("wrapper.one_target",W.includes('p["proof"]["target_count"] == 1'));
 ck("wrapper.first_attempt",W.includes('os.environ["GITHUB_RUN_ATTEMPT"] == "1"')&&W.includes('{str(x["id"]) for x in runs["workflow_runs"]} == {ctx["run_id"]}'));
 eq("proof.targets",O.proof.target_order,[C.target]);eq("proof.count",O.proof.target_count,1);eq("proof.endpoint_count",O.proof.endpoint_count,2);eq("proof.endpoint_counts",O.proof.endpoint_counts,[2]);
 eq("proof.frozen_commit",O.proof.source_commit,F.source_commit);eq("proof.frozen_tree",O.proof.source_tree,F.source_tree);
 eq("proof.plan_identity",[O.proof.plan_path,O.proof.plan_sha256,O.proof.plan_bytes],[F.source_plan.path,record("proof_plan").pin.sha256,record("proof_plan").pin.bytes]);
 eq("proof.bundle",[O.proof.source_bundle.path,O.proof.source_bundle.sha256,O.proof.source_bundle.bytes],[C.control_directory+"/assets/"+C.source_bundle_filename,A.bundle.sha256,A.bundle.bytes]);
 eq("proof.base_commit",O.proof.base_commit,F.bundle_base);
 for(const k of ["checker_sha256","checker_source_commit","compiler_sha256","controller_sha256","intake_sha256","utility_sha256","accepted_input_pairs"])eq("proof.shared_runtime."+k,O.proof[k],BO.proof[k]);
 eq("source.exact_admission",record("source").pin,A.source);eq("source.freeze_object",F,A.freeze);
 eq("source.local_remote_forbidden",SC.local_objects_remote_get_forbidden,true);eq("source.source_contract",SC.source,record("source").pin);
 eq("source.plan_admission",record("proof_plan").pin,A.source_plan);eq("source.required_admission",record("required104_historical").pin,A.required104);
 eq("source.api_identity",SA.source.git_blob||SA.source.pin?.git_blob,record("source").pin.git_blob);
 eq("source.current_descriptor_module",D.module,C.target);eq("source.current_descriptor_pin",{git_blob:D.git_blob,sha256:D.sha256,bytes:D.bytes},record("source").pin);
 eq("source.descriptor_endpoints",D.endpoints,P.modules[C.target].endpoints);eq("source.endpoints_count",D.endpoints.length,2);
 eq("source.plan_target_order",P.target_order,[C.target]);eq("source.plan_modules",Object.keys(P.modules),[C.target]);eq("source.plan_options",P.modules[C.target].options,D.options);
 eq("source.plan_native_input",P.native_input,O.accepted_input);eq("source.freeze_native_input",F.actual_input,O.accepted_input);
 eq("source.freeze_counts",[F.target_count,F.proof_modules,F.printed_endpoints,F.required_project_dependencies],[1,1,2,104]);
 const oldPlan=json("baseline_source_plan");for(const k of ["runner_path","runner_sha256","intake_path","intake_sha256","utility_path","utility_sha256","legacy_intake_path","legacy_intake_sha256","runtime","limits","native_input","required_result_intake"])eq("source.shared_plan."+k,P[k],oldPlan[k]);
 const raw=body("source");ck("source.strict_lexical_guard",!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(raw));
 const imports=[...raw.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);eq("source.exact_imports",imports,D.imports);
 const prints=[...raw.matchAll(/^#print axioms\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);eq("source.print_order",prints,D.endpoints.map(x=>x.slice(x.lastIndexOf(".")+1)));
 eq("source.complete_public_type_count",SA.public_types.length,2);
 for(const [i,t]of SA.public_types.entries()){ck("source.public_header_present."+i,raw.includes(t.header));pin("source.public_header_pin."+i,t.header,t.pin);eq("source.public_name."+i,t.name,D.endpoints[i]);eq("source.public_contract."+i,SC.public_types[i],t);eq("source.descriptor_header."+i,D.intended_types[i].source_header,t.header);}
 eq("input.map_size",Object.keys(M).length,624);eq("input.pairs",O.accepted_input.pairs,624);eq("input.required_size",Object.keys(R.records).length,104);
 eq("input.current_records_identical",N.records,R.records);eq("input.historical_container_preserved",N.historical_container,record("required104_historical").pin);
 eq("input.historical_annotation",Object.keys(R.per_target),["P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"]);
 eq("input.current_target_annotation",Object.keys(N.per_target),[C.target]);
 const names=new Set();function visit(n){if(!n.startsWith("P196."))return;if(names.has(n))return;ck("input.import_exists."+n,!!M[n]);if(!M[n])return;names.add(n);for(const v of M[n].imports)visit(v);}for(const n of imports)visit(n);
 eq("input.derived_closure",[...names].sort(),Object.keys(R.records).sort());eq("input.current_per_target",N.per_target[C.target],[...names].sort());eq("input.descriptor_closure",D.required_project_dependency_names,[...names].sort());
 eq("input.count_split",[R.original_record_count,R.accepted_tail_count,R.accepted_carry_count],[102,1,1]);
 for(const n of Object.keys(R.records)){eq("input.complete_accepted_record."+n,R.records[n],M[n]);eq("input.actual_staging_record."+n,ST.accepted_dependency_bindings[n],M[n]);}
 ck("input.target_unaccepted_and_unselected",!M[C.target]&&N.pending_same_cohort.length===0);
 eq("input.current_validator",P.intake_sha256,record("input_validator").pin.sha256);eq("input.current_validator_binding",API.selected_input_validator,record("input_validator").pin);
 eq("input.adjacent_historical",API.mandatory_adjacent_historical_validator,record("historical_validator").pin);
 const IP=json("input_plan");for(const k of ["intake_path","intake_sha256","utility_path","utility_sha256","legacy_intake_path","legacy_intake_sha256","runtime","limits"])eq("input.plan_runtime."+k,P[k],IP[k]);
 eq("input.exact_plan_status",IP.status,"ORIGINAL_CARRY08_PASSED_PREFIX_FROM_FAILED_NATIVE_BATCH_INPUT_PLAN");
 eq("input.full_map_hash",record("input_map").pin.sha256,O.accepted_input.modules_sha256);eq("input.full_receipt_hash",record("input_receipt").pin.sha256,O.accepted_input.intake_receipt_sha256);eq("input.full_plan_hash",record("input_plan").pin.sha256,O.accepted_input.source_plan_sha256);
 let count=0,unchanged=0;for(const group of API.function_API.groups){const old=group.file==="wrapper"?BW:body(roles[group.file]),now=group.file==="wrapper"?W:old;pin("function.source_old."+group.file,old,group.baseline_source);pin("function.source_current."+group.file,now,group.current_source);
  for(const d of group.definitions){count++;if(d.whole_bytes_unchanged)unchanged++;const id=group.file+"."+d.name;eq("function.baseline_slice."+id,old.slice(d.baseline.start_utf16,d.baseline.end_utf16),d.baseline.text);eq("function.current_slice."+id,now.slice(d.current.start_utf16,d.current.end_utf16),d.current.text);pin("function.baseline_pin."+id,d.baseline.text,d.baseline.pin);pin("function.current_pin."+id,d.current.text,d.current.pin);eq("function.header_unchanged."+id,d.current.header,d.baseline.header);ck("function.header_containment."+id,d.current.start_utf16<d.current.header_end_utf16&&d.current.header_end_utf16<=d.current.end_utf16);eq("function.header_slice."+id,now.slice(d.current.start_utf16,d.current.header_end_utf16),d.current.header);eq("function.unchanged_flag."+id,d.whole_bytes_unchanged,d.baseline.text===d.current.text);if(!d.whole_bytes_unchanged){eq("function.only_changed",id,"wrapper.common");eq("function.common_identity_delta",d.current.text,d.baseline.text.replace("e8-hosted-native-fixed-carry624-sixth03-wrapper-plan-v1","e8-hosted-native-fixed-carry624-phase-nine-fifth-wrapper-plan-v1"));}}
 }
 eq("function.count",count,65);eq("function.unchanged",unchanged,64);
 for(const [kind,s]of [["baseline",BWF],["current",WF]])for(const [i,b]of API.workflow_python_blocks[kind].entries()){eq("workflow.python_slice."+kind+"."+i,s.slice(b.start_utf16,b.end_utf16),b.text);pin("workflow.python_pin."+kind+"."+i,b.text,b.pin);}
 ck("workflow.wrapper_hash_guard",WF.includes("assert plan['wrapper']['sha256']=='"+record("current_wrapper").pin.sha256+"'"));ck("workflow.wrapper_byte_guard",WF.includes("assert plan['wrapper']['bytes']=="+record("current_wrapper").pin.bytes));
 ck("workflow.outer_hash_guard",WF.includes(record("current_outer").pin.sha256));ck("workflow.first_attempt_guard",WF.includes("github.run_attempt")&&WF.includes("GITHUB_RUN_ATTEMPT"));
 const sparse=WF.match(/          sparse-checkout: \|\n([\s\S]*?)(?=      - )/);ck("workflow.sparse_block",!!sparse);const paths=sparse[1].split("\n").map(x=>x.trim()).filter(x=>x.startsWith("/")).map(x=>x.slice(1));
 eq("runtime.path_count",paths.length,98);eq("runtime.path_set",paths,RC.entries.map(x=>x.path));eq("runtime.unique_paths",new Set(paths).size,98);eq("runtime.carry_prefix_paths",paths.filter(x=>x.startsWith("reports/research/EightCarry08AfterTail623Intake01/")).length,70);ck("runtime.no_wrong_aftercarry_prefix",paths.every(x=>!x.includes("EightCarry08AfterCarry624")));
 const aliasMap=new Map(B.files.map(x=>[x.path,x.pin]));for(const a of B.opaque_aliases)aliasMap.set(a.path,a.pin);
 for(const e of RC.entries){if(e.kind.startsWith("EXACT_"))eq("runtime.new_alias."+e.path,aliasMap.get(e.path),e.pin);else{const b=BC.inherited.find(x=>x.path===e.path);ck("runtime.fixed_binding_exists."+e.path,!!b);if(b)eq("runtime.fixed_binding_exact."+e.path,e.entry,b.entry);}}
 for(const [name,d]of Object.entries(O.helpers))ck("runtime.helper_is_checked_out."+name,paths.includes(d.path));
 ck("runtime.wrapper_is_checked_out",paths.includes(O.wrapper.path));ck("runtime.outer_is_checked_out",paths.includes(C.control_directory+"/wrapper_plan.json"));ck("runtime.bundle_is_checked_out",paths.includes(O.proof.source_bundle.path));
 for(const a of RC.direct_source_aliases){ck("runtime.direct_asset."+a.path,paths.includes(a.path));const row=B.original_files.find(x=>x.path===a.origin_path);ck("runtime.actual_original_asset_exists."+a.path,!!row);if(row)eq("runtime.actual_original_asset_identity."+a.path,[row.git_blob_sha,row.sha256,row.bytes],[a.pin.git_blob,a.pin.sha256,a.pin.bytes]);}
 eq("runtime.generated_archive_count",RC.generated_files.length,2);for(const g of RC.generated_files)ck("runtime.generated_before_common."+g.path,g.before_common===true&&!paths.includes(g.path));
 eq("runtime.intake_archive_unchanged",O.intake_transport,BO.intake_transport);eq("runtime.caps_unchanged",O.limits,BO.limits);eq("runtime.actual_artifact_unchanged",O.runtime_artifact,BO.runtime_artifact);
 eq("scope.one_current_target",SC.target_order,[C.target]);eq("scope.two_current_endpoints",SC.endpoint_counts,[2]);eq("scope.no_accepted_compile",SC.accepted_sources_compiled,0);eq("scope.no_accepted_replay",SC.accepted_objects_replayed,0);
 eq("scope.actual_result_null",SC.current_native_result,null);eq("scope.independent_current_review_pending",SC.current_independent_control_review,null);eq("scope.no_mathematical_acceptance",SC.new_mathematical_acceptance,false);
 eq("gate.hash",P.runner_sha256,record("gate").pin.sha256);eq("gate.utility_hash",P.utility_sha256,record("utility").pin.sha256);eq("gate.type_print_qualification",API.gate.imported_audit_type_print,false);
 eq("original.publication_files",B.original_files.length,381);eq("original.graft",C.source_tree,A.original.subtree.sha);eq("original.path",C.source_prefix,A.original.subtree.path);
 eq("original.whole_binding",record("original_whole").pin,A.original.whole);eq("original.publication_binding",record("original_publication").pin,A.original.publication);
 return{schema:"p196.phase-nine-fifth-first-native-author-static-checks-v1",status:checks.every(c=>c.pass)?"PASS_STATIC_CONTROLS_AND_SOURCE_BINDING_ONLY":"FAIL",checks,check_count:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,failures:checks.filter(c=>!c.pass),source_proof_evaluations:0,source_helper_invocations:0,compiler_invocations:0,checker_invocations:0,original_requests:0,opaque_body_reads:0,local_remote_gets:0,ref_mutations:0};
}
