import fs from "node:fs";
import {dirname,join} from "node:path";
import {fileURLToPath} from "node:url";
import {createRequire} from "node:module";
const base=dirname(fileURLToPath(import.meta.url));
const {H}=createRequire(import.meta.url)("./hash_runtime.cjs");
function checkReceiver32Source(I,H){
 const C=[],ck=(name,pass)=>C.push({name,pass:pass===true});
 const norm=v=>Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const P=({bytes,sha256,git_blob})=>({bytes,sha256,git_blob});
 const F=I.files,J=k=>JSON.parse(F[k]),d=J("CONTROL_DELTA.json"),m=J("CURRENT_FILE_MANIFEST.json"),r=J("REVIEW_CONTRACT.json"),p=J("RECEIVE_PLAN.json"),fb=J("FUNCTION_BINDINGS.json");
 ck("exact_current_source_core",I.actual_core.sha===I.source_core&&I.source_core==="eac327f582057008697fae421763e798745e72f1");
 ck("actual_source_tree",I.actual_core.tree.sha==="655b7a7c9d5d762708584865af39e2b00de94fc4");
 ck("actual_source_single_retired_parent",eq(I.actual_core.parents.map(x=>x.sha),["e6cb43efbe2b8d7cb680ce05884324ed6953cc7a"]));
 ck("seventeen_complete_files",Object.keys(F).length===17&&m.file_count===16&&Object.keys(m.files).length===16);
 for(const [k,pin]of Object.entries(m.files))ck("manifest_pin_"+k,eq(H(F[k]),pin));
 ck("current_receiver_pin",eq(H(F["receive_originals.py"]),d.receiver.current)&&eq(d.receiver.current,r.receiver_pin));
 ck("baseline_receiver_pin",eq(H(I.baseline.receiver),d.receiver.baseline));
 ck("current_workflow_pin",eq(H(F["workflow_candidate.yml.txt"]),d.workflow.current)&&eq(d.workflow.current,r.workflow_pin)&&eq(r.workflow_pin,p.workflow_pin));
 ck("baseline_workflow_pin",eq(H(I.baseline.workflow),d.workflow.baseline));
 for(const [key,before,after,spec]of [["receiver",I.baseline.receiver,F["receive_originals.py"],d.receiver],["workflow",I.baseline.workflow,F["workflow_candidate.yml.txt"],d.workflow]]){
   let x=before;for(const [i,f]of spec.replacements.entries()){ck(key+"_forward_count_"+i,x.split(f.before).length-1===f.count);x=x.split(f.before).join(f.after);}
   ck(key+"_complete_forward_exact",x===after);
   x=after;for(const [i,f]of [...spec.replacements].reverse().entries()){ck(key+"_inverse_count_"+i,x.split(f.after).length-1===f.count);x=x.split(f.after).join(f.before);}
   ck(key+"_complete_inverse_exact",x===before);
 }
 ck("exact_fourteen_receiver_frames",d.receiver.replacements.length===14);ck("exact_two_workflow_frames",d.workflow.replacements.length===2);
 ck("whole_validator_literal",F["validate_originals.py"]===I.baseline.validator&&eq(H(F["validate_originals.py"]),r.validator_pin));
 const stageAt=I.original.controller.indexOf("    def stage("),stageEnd=I.original.controller.indexOf("\n    def ",stageAt+1);
 ck("original_stage_literal",stageAt>=0&&F["NativeGate.stage.py.txt"]===I.original.controller.slice(stageAt,stageEnd+1)&&eq(H(F["NativeGate.stage.py.txt"]),P(d.original_stage)));

 function blocks(s){const a=[...s.matchAll(/^(?:def|class) ([A-Za-z0-9_]+)/gm)];return a.map((v,i)=>({name:v[1],body:s.slice(v.index,a[i+1]?.index??s.length)}));}
 const before=blocks(I.baseline.receiver),after=blocks(F["receive_originals.py"]);
 ck("all_twenty_six_named_blocks",before.length===26&&after.length===26&&eq(before.map(x=>x.name),after.map(x=>x.name))&&fb.receiver_block_count===26);
 const changed=[];
 for(let i=0;i<after.length;i++){const b=before[i],a=after[i],q=fb.receiver_blocks.find(x=>x.name===a.name);ck("block_current_pin_"+a.name,!!q&&eq(H(a.body),q.current));ck("block_baseline_pin_"+a.name,!!q&&eq(H(b.body),q.baseline));ck("block_literal_flag_"+a.name,!!q&&q.literal===(a.body===b.body));if(a.body!==b.body)changed.push(a.name);}
 ck("four_changed_and_twenty_two_literal_blocks",eq(changed,["review_gate","publish_group","publish_batch","main"])&&eq(changed,fb.changed_receiver_blocks)&&fb.unchanged_receiver_blocks.length===22);
 ck("receive_api_extract_algorithms_literal",["api","api_json","verify_original_metadata","copy_bounded","receive","tree_lookup","publish_blob","publish_files","interrupted"].every(n=>before.find(x=>x.name===n).body===after.find(x=>x.name===n).body));
 const nf=JSON.parse(I.baseline.frozen_plan);
 for(const q of d.baseline_reference_normalization.fields){ck("baseline_normalization_before_"+q.field,eq(nf[q.field],q.before));nf[q.field]=q.after;}
 ck("baseline_exact_six_activation_fields",d.baseline_reference_normalization.fields.length===6&&eq(nf,JSON.parse(I.baseline.prepared_plan)));
 ck("baseline_prepared_pin",eq(H(I.baseline.prepared_plan),P(d.baseline_reference_normalization.prepared_plan_origin)));
 ck("current_prepared_plan_pin",eq(H(F["RECEIVE_PLAN.json"]),r.prepared_plan_pin));
 ck("current_author_excluded",r.author===p.source_author&&p.source_author==="Native117 /root/native117_retry"&&r.two_distinct_non_author_reviewers_required===true&&F["receive_originals.py"].includes('report["reviewer"] != "Native117 /root/native117_retry"'));
 ck("current_schema_pair",p.schema==="p196-one-bundle-task32-receiver-plan-v1"&&r.report_schema==="p196-one-bundle-task32-receiver-control-review-v1");
 ck("inactive_unbound_six_fields",p.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>p[k]===null));
 ck("fixed_one_provider_one_endpoint_ten_members",p.selected_module_count===1&&p.full_endpoint_count===1&&p.selected_member_count===10&&p.group_count===1);
 ck("single_original_no_retry",p.original_download_limit===1&&p.per_original_download_limit===1&&p.automatic_retry===false);
 ck("no_native_or_ref_mutations",p.native_processes===0&&p.accepted_proof_replays===0&&p.forbidden_ref_mutation===true&&eq(p.allowed_api_mutations,["git/blobs","git/trees","git/commits"]));
 ck("current_owner_branch_paths",p.owner==="Root95"&&p.branch==="research/serotine95-affine-nine-consumers-r1-native-20261224"&&p.workflow_path===".github/workflows/research-serotine95-receive-task32.yml"&&p.output_prefix==="research/checkpoints/serotine95-received-task32-original");
 ck("previous_native_and_receiver_forbidden",p.forbidden_active_workflows.includes(".github/workflows/research-serotine95-next-history.yml")&&p.forbidden_active_workflows.includes(".github/workflows/research-serotine95-receive-task16-binary.yml")&&eq(p.forbidden_active_workflows,r.forbidden_active_workflows));
 ck("literal_receipt_multipliers",(F["receive_originals.py"].match(/3\s*\*\s*len\(verified\)/g)||[]).length===2&&d.receipt_count_invariant.batch_literal===3);
 for(const [k,pin]of Object.entries(p.input_pins))ck("runtime_input_pin_"+k,eq(H(F[k]),pin));
 ck("one_exact_case_pin",p.cases.length===1&&p.cases[0].case_id==="run-52250630316"&&p.cases[0].path==="cases/run-52250630316/CASE.json"&&eq(p.cases[0].pin,H(F[p.cases[0].path])));
 return C;
}
function checkReceiver32Case(I,H){
 const C=[],ck=(name,pass)=>C.push({name,pass:pass===true});
 const norm=v=>Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),P=({bytes,sha256,git_blob})=>({bytes,sha256,git_blob}),pair=({bytes,sha256})=>({bytes,sha256});
 const F=I.files,J=k=>JSON.parse(F[k]),plan=J("RECEIVE_PLAN.json"),c=J("cases/run-52250630316/CASE.json"),p=c.providers[0],a=J("INPUT_AUTHORITY.json"),sb=J("STAGE_RECORD_BINDINGS.json");
 const r=JSON.parse(I.original.result),input=JSON.parse(I.original.actual_input),rec=JSON.parse(I.original.recovery),am=JSON.parse(I.original.artifacts),scope=JSON.parse(I.original.scope),union=JSON.parse(I.original.provider_union);
 const accepted=r.accepted_authority[0],artifact=am.artifacts.find(x=>x.id===18031786794);
 ck("root_saved_result_whole_pin",eq(H(I.original.result),P(a.original_result))&&eq(P(a.original_result),P(a.formal_acceptance_location)));
 ck("root_saved_input_whole_pin",eq(H(I.original.actual_input),P(a.actual_input)));
 ck("root_saved_recovery_whole_pin",eq(H(I.original.recovery),P(a.original_recovery)));
 ck("root_saved_artifacts_whole_pin",eq(H(I.original.artifacts),P(a.artifact_metadata_origin)));
 ck("actual_partial_acceptance",r.transcript_valid===true&&r.checks_passed===182&&r.checks_failed===0&&r.accepted_module_count===1&&r.accepted_endpoint_count===1&&r.native_stage_count===4);
 ck("root_original_identity",eq(r.identity,input.identity)&&eq(r.identity,{run_id:52250630316,job_id:161580831138,run_attempt:1,head:"3f4971c46d21b8cf03f12e12a305b7d13290c2de"}));
 ck("case_original_identity",["run_id","job_id","run_attempt","head"].every(k=>c.original[k]===r.identity[k]));
 ck("original_terminal_metadata",input.originalMetadata.run.id===c.original.run_id&&input.originalMetadata.run.head_sha===c.original.head&&input.originalMetadata.job.id===c.original.job_id&&input.originalMetadata.run.conclusion==="failure"&&c.original_conclusion==="failure");
 ck("complete_frozen_scope",F["cases/run-52250630316/ORIGINAL_SCOPE.json"]===I.original.scope&&eq(c.original_scope,scope)&&eq(input.scope,scope)&&eq(H(I.original.scope),c.original_scope_pin));
 ck("exact_current_native_source_packet",c.original_source_packet_commit===r.source_core&&r.source_core==="100db472c581e41edc1a23532cfb64fbcde7970c"&&scope.source_commit===r.source_core);
 ck("complete_original_two_target_partition",scope.targets.length===2&&eq(c.original_partition,r.partition)&&c.full_cohort_acceptance_present===false);
 ck("Task33_failure_never_selected",eq(r.partition.failed,["P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction"])&&c.providers.length===1&&c.providers.every(x=>x.module!=="P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction"));
 ck("exact_bundle_artifact_metadata",eq(a.artifact_metadata,artifact)&&c.original.artifact_id===artifact.id&&c.original.artifact_name===artifact.name&&c.original.zip_bytes===artifact.size_in_bytes&&"sha256:"+c.original.zip_sha256===artifact.digest);
 ck("exact_inner_bundle_pin",c.original.tar_bytes===r.original_inner_bundle.bytes&&c.original.tar_sha256===r.original_inner_bundle.sha256&&c.original.tar_member===r.original_inner_bundle.member&&eq(a.bundle_transport_receipt,r.original_inner_bundle));
 ck("archive_unspent_and_exclusive",c.archive_latch.owner==="Root95"&&c.archive_latch.state==="UNREQUESTED0"&&c.archive_latch.requests===0&&c.archive_latch.maximum_requests===1&&eq(c.archive_latch,a.archive_latch));
 ck("closed_original_and_parser",c.original_terminal_latch==="CLOSED_SPENT1"&&c.saved_parser_latch==="CLOSED_SPENT1"&&rec.original_requests===1&&rec.parser_invocations===1&&rec.archive_requests===0);
 ck("complete_original_accepted_record",eq(c.original_accepted_records,r.accepted)&&eq(p.accepted_record,r.accepted[0])&&eq(p.accepted_record,accepted.accepted_record));
 ck("one_module_one_endpoint_selected",eq(plan.module_order,r.verified_accepted_modules)&&p.module===accepted.module&&p.endpoints.length===1&&eq(p.endpoints,accepted.full_type_inventory.endpoints)&&p.original_target_index===1);
 ck("standalone_no_canonical_promotion",p.accepted_key===null&&p.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&p.accepted_record.canonical_replay_key===null&&p.accepted_record.trace===null);
 ck("exact_accepted_source_origin",eq(p.source_authority,accepted.source_origin)&&eq(p.source,P(accepted.source_origin))&&eq(a.source_origins,[accepted.source_origin]));
 ck("exact_original_audit_origin",eq(p.audit_authority,accepted.audit_origin)&&eq(p.audit,P(accepted.audit_origin))&&eq(a.audit_origins,[accepted.audit_origin]));
 ck("exact_accepted_object_pair",eq(p.object,accepted.object)&&p.object.bytes===1272328&&p.object.sha256==="22682eb6196f3795741e08105ecae81860281810eeb8bc5dd23dd83e5dc034bb");
 ck("complete_all_four_type_maps_and_callers",eq(p.full_type,accepted.full_type_inventory));
 ck("complete_imported_endpoint_count",p.accepted_record.explicit_imported_types===1&&p.full_type.explicit_argument_counts[p.endpoints[0]]===9);
 ck("accepted_source_and_audit_copy_pins",eq(H(F["cases/run-52250630316/sources/OneSixFourteenEightIncoming.lean.txt"]),p.source)&&eq(H(F["cases/run-52250630316/audits/OneSixFourteenEightIncoming.lean.txt"]),p.audit));

 ck("complete_original123_object_map",c.original_old_module_count===123&&Object.keys(c.expected_old_objects).length===123&&eq(c.expected_old_objects,r.complete_expected_old_objects));
 ck("complete_retained_union_pin",eq(H(I.original.provider_union),P(a.existing_provider_union))&&eq(H(I.original.provider_union),r.provider_union_pin)&&union.providers.length===123);
 ck("same_current_source_controller_pin",eq(H(I.original.controller),P(a.source_packet))&&eq(H(I.original.controller),accepted.source_controller_pin));
 const projected=Object.fromEntries(union.providers.map(q=>[q.module,pair(q.object)]));
 ck("original123_matches_retained_union",eq(c.expected_old_objects,projected));
 ck("exact_two_direct_imports",eq(p.imports,accepted.imports)&&p.imports.length===2&&eq(Object.keys(p.direct_dependency_pins).sort(),[...p.imports].sort()));
 for(const dep of p.imports){const node=union.providers.find(q=>q.module===dep);ck("direct_source_object_pair_"+dep,!!node&&eq(p.direct_dependency_pins[dep],{source:pair(node.source),object:pair(node.object)}));}
 ck("current_dependency_context",c.dependency_context_sha256===accepted.dependency_context_sha256&&c.dependency_context_sha256===p.accepted_record.dependency_context_sha256);
 ck("official_checker_runtime_pin",c.runtime.checker_sha256===r.declared_checker_sha256&&c.runtime.checker_sha256===p.accepted_record.checker.sha256);
 ck("retained_official_lean_pin",I.original.runtime_restore.includes('LEAN_SHA = "'+c.runtime.lean_sha256+'"')&&I.original.runtime_restore.includes('CHECKER_SHA = "'+c.runtime.checker_sha256+'"'));
 ck("strict_runtime_flags",eq(c.runtime.flags,["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"])&&c.runtime.address_space_limit_bytes===8589934592);
 const path=p.module.replaceAll(".","/"),expectedPaths={source:"actual-target-files/"+path+".lean",object:"actual-target-files/"+path+".olean",audit:"original-target-inputs/"+p.module+"/audit.lean.txt",accepted_record:"accepted-modules/"+p.module+".json",compile_receipt:"stages/01-compile.json",replay_receipt:"stages/01-replay.json",audit_receipt:"stages/01-audit.json"};
 ck("exact_seven_selected_provider_members",eq(p.member_paths,expectedPaths));
 ck("exact_three_shared_metadata_members",eq(c.shared_member_paths,{dependency_context:"dependency-context.json",run_identity:"actual-run-identity.json",artifact_bindings:"artifact-bindings.json"}));
 ck("exact_ten_unique_members",c.selected_member_count===10&&new Set([...Object.values(p.member_paths),...Object.values(c.shared_member_paths)]).size===10);
 ck("exact_one_output_directory",c.output_prefix===plan.output_prefix+"/"+c.case_id&&c.case_id==="run-52250630316");
 const stageRecords=r.stages.slice(0,3).map(q=>{const z={...q};delete z.name;return z;});
 ck("all_three_saved_records_exact",eq(p.saved_stage_records,stageRecords)&&eq(sb.bindings,r.stage_record_bindings.slice(0,3)));
 ck("all_three_original_receipt_pins",eq(sb.accepted_receipts,p.accepted_record.stage_receipts)&&sb.serialized_record_pins.length===3);
 const pyJson=v=>JSON.stringify(norm(v),null,2).replace(/[\u007f-\uffff]/g,x=>"\\u"+x.charCodeAt(0).toString(16).padStart(4,"0"))+"\n";
 let receiptBytes=0;
 for(let i=0;i<3;i++){
   const s=p.saved_stage_records[i],receipt=p.accepted_record.stage_receipts[i],kind=["compile","replay","audit"][i],pin=H(pyJson(s));
   ck("stage_"+kind+"_serialized_pin",eq(pin,P(sb.serialized_record_pins[i]))&&pin.sha256===receipt.sha256);
   receiptBytes+=pin.bytes;
   ck("stage_"+kind+"_original_pass",s.kind===kind&&s.module===p.module&&s.status==="PASS"&&s.returncode===0&&s.failure===null&&!s.warning_seen&&!s.timed_out&&!s.interrupted);
   ck("stage_"+kind+"_whole_two_target_source_map",eq(s.source_hashes_before,Object.fromEntries(scope.targets.map(t=>[t.module,t.source_sha256])))&&eq(s.source_hashes_before,s.source_hashes_after));
   ck("stage_"+kind+"_unchanged_failed_target_object",s.object_hashes_after[scope.targets[1].module]===null&&Object.keys(s.object_hashes_after).length===2);
   ck("stage_"+kind+"_same_object",eq(s.object_hashes_after[p.module],p.object)&&(kind==="compile"?s.object_hashes_before[p.module]===null:eq(s.object_hashes_before[p.module],p.object)));
   ck("stage_"+kind+"_context",s.dependency_context_sha256===c.dependency_context_sha256&&s.cwd===c.runtime.context_path);
 }
 const known=p.source.bytes+p.object.bytes+p.audit.bytes+receiptBytes+H(pyJson(p.accepted_record)).bytes;
 ck("exact_selected_member_caps",known===1296808&&a.caps.known_selected_nonshared_bytes===known&&c.limits.max_selected_total_bytes===known+3*1048576&&c.limits.max_selected_total_bytes===4442536);
 ck("measured_archive_and_object_caps",c.limits.max_zip_bytes===c.original.zip_bytes&&c.limits.max_tar_gzip_bytes===c.original.tar_bytes&&c.limits.max_zip_uncompressed_bytes===c.original.tar_bytes&&c.limits.max_object_bytes===p.object.bytes);
 ck("retained_pool_and_no_native_credit",a.old_module_count===123&&a.prospective_import_provider_count===124&&a.original_archive_requests===0&&a.native_processes===0&&a.accepted_proof_replays===0);
 ck("standard_axioms_only",eq(Object.keys(p.accepted_record.observed_axioms),p.endpoints)&&Object.values(p.accepted_record.observed_axioms).every(xs=>xs.length===new Set(xs).size&&xs.every(x=>["Classical.choice","Quot.sound","propext"].includes(x))));
 return C;
}
function checkReceiver32Binding(I,H){
 const C=[],ck=(name,pass)=>C.push({name,pass:pass===true});
 const norm=v=>Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),P=({bytes,sha256,git_blob})=>({bytes,sha256,git_blob});
 const x=I.binding,b=JSON.parse(x.text),F=I.files,prefix="research/checkpoints/serotine95-receive-task32-original";
 ck("bound_actual_source_identity",b.source_commit===I.actual_core.sha&&b.source_tree===I.actual_core.tree.sha&&b.source_subtree===x.coreSubtree);
 ck("bound_actual_parent_identity",b.source_parent===I.actual_core.parents[0].sha&&b.source_parent_tree==="ad95e419f770f97694087d92f3c0d585b08a9332");
 ck("exact_seventeen_bound_files",b.source_file_count===17&&Object.keys(b.source_files).length===17&&eq(Object.keys(b.source_files).sort(),Object.keys(F).sort()));
 for(const [name,ref]of Object.entries(b.source_files)){
   ck("bound_origin_"+name,ref.commit===I.source_core&&ref.path===prefix+"/"+name);
   ck("bound_body_"+name,eq(P(ref),H(F[name])));
 }
 const projection=d=>d.map(({path,before,after})=>({path,before,after})).sort((a,b)=>a.path.localeCompare(b.path));
 ck("exact_actual_source_delta",eq(projection(b.actual_git_delta),projection(x.sourceDiff))&&x.sourceDiff.length===17&&x.sourceDiff.every(d=>d.before===null&&d.after));
 for(const d of x.sourceDiff){const name=d.path.slice(prefix.length+1);ck("actual_git_leaf_"+name,d.path===prefix+"/"+name&&d.after.type==="blob"&&d.after.mode==="100644"&&d.after.sha===H(F[name]).git_blob&&d.after.size===H(F[name]).bytes);}
 ck("actual_binding_parent",x.actualBinding.sha==="3afac67e247da431e213d54477badc0d131c7886"&&eq(x.actualBinding.parents.map(p=>p.sha),[I.source_core]));
 ck("actual_author_parent",x.actualAuthor.sha==="70923d5b88c67c1cd46ec2dc5e614dc5003d31d0"&&eq(x.actualAuthor.parents.map(p=>p.sha),[x.actualBinding.sha]));
 ck("actual_final_parent",x.actualFinal.sha==="a5da873b4663ee9df5d568411204994856c1f9f4"&&eq(x.actualFinal.parents.map(p=>p.sha),[x.actualAuthor.sha]));
 ck("all_source_core_bytes_survive_author_final",x.authorDiff.length===13&&x.authorDiff.every(d=>d.before===null&&d.after&&(d.path.startsWith(prefix+"/binding/")||d.path.startsWith(prefix+"/author_checks/")||d.path===prefix+"/PUBLICATION_READBACK.json")));
 for(const [field,file]of [["receiver_pin","receive_originals.py"],["validator_pin","validate_originals.py"],["workflow_pin","workflow_candidate.yml.txt"],["prepared_plan_pin","RECEIVE_PLAN.json"]])ck("bound_execution_pin_"+field,eq(b[field],H(F[file])));
 ck("current_binding_no_authority_promotion",b.archive_requests===0&&b.original_parser_invocations===0&&b.native_processes===0&&b.accepted_proof_replays===0&&b.activated===false&&b.retention_performed===false);
 ck("current_binding_review_identity",b.source_author==="Native117 /root/native117_retry"&&b.report_schema==="p196-one-bundle-task32-receiver-control-review-v1"&&b.controls_pending===true);
 ck("current_binding_scope",eq(b.scope,{selected_modules:["P196.Actual196NongrowthAdjacency.OneSixFourteenEightIncoming"],selected_module_count:1,full_endpoint_count:1,selected_member_count:10,original_stage_receipts:3,historical_provider_count:123,prospective_provider_count:124}));
 return C;
}
const I=JSON.parse(fs.readFileSync(join(base,"ROOT_REVIEW_INPUTS.json"),"utf8"));
const groups={source:checkReceiver32Source(I,H),case_data:checkReceiver32Case(I,H),binding:checkReceiver32Binding(I,H)};
const checks=Object.values(groups).flat(),report=JSON.parse(fs.readFileSync(join(base,"ROOT_CONTROL_REVIEW.json"),"utf8"));
if(report.source_commit!==I.source_core||report.checks_passed!==checks.filter(x=>x.pass).length||report.checks_failed!==checks.filter(x=>!x.pass).length)throw Error("Current report binding mismatch");
process.stdout.write(JSON.stringify({checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,groups,original_requests:0,native_processes:0},null,2)+"\n");
if(checks.some(x=>!x.pass))process.exitCode=1;
