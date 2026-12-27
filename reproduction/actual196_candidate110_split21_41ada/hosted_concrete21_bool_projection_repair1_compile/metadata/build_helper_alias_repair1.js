function buildConcreteHelperAliasRepair(i,H) {
 const old=i.old,files=Object.fromEntries(i.manifest.files.map(r=>[r.path,{...r,mode:r.mode||"100644"}])),raw={},changed=[],journals=[];
 const history="history/helper_alias_repair1/";
 for(const p of ["source_manifest.json","review_request.json","owned_decoder/review_request.json"])files[p]={path:p,mode:"100644",...H.pinText(old[p])};
 const preserve=p=>{if(files[p]&&!files[history+p])files[history+p]={...files[p],path:history+p};};
 const put=(p,t)=>{const pin=H.pinText(t);if(files[p]&&files[p].git_blob!==pin.git_blob){preserve(p);if(!changed.includes(p))changed.push(p);}raw[p]=t;files[p]={path:p,mode:"100644",...pin};return pin;};
 const json=(p,v)=>put(p,JSON.stringify(v,null,2)+"\n");
 const pin=p=>({bytes:files[p].bytes,sha256:files[p].sha256,git_blob:files[p].git_blob});
 const desc=p=>({path:p,...pin(p)});
 const clone=x=>JSON.parse(JSON.stringify(x));
 const oldPlan=JSON.parse(old["plan.json"]),oldBranch=oldPlan.branch,newBranch="research/41ada-candidate110-concrete21-bool-projection-repair1-helper-alias1-compile",newWorkflow=".github/workflows/research-41ada-candidate110-concrete21-bool-projection-repair1-helper-alias1-compile.yml";
 const replace=(path,steps)=>{let t=old[path];const operations=[];for(const step of steps){const positions=[];let at=0;while((at=t.indexOf(step.from,at))>=0){positions.push(at);at+=step.from.length;}if(positions.length!==step.count)throw Error(path+" replacement count");const before=H.pinText(t);t=t.split(step.from).join(step.to);operations.push({...step,positions,before,after:H.pinText(t)});}let inverse=t;for(const step of [...steps].reverse()){if(inverse.split(step.to).length-1!==step.count)throw Error(path+" inverse count");inverse=inverse.split(step.to).join(step.from);}if(inverse!==old[path])throw Error(path+" inverse");put(path,t);journals.push({path,parent:H.pinText(old[path]),current:H.pinText(t),operations,operation_count:steps.length,substitutions:steps.reduce((n,x)=>n+x.count,0),forward_exact:true,inverse_exact:true});};
 for(const row of i.defect.missing_aliases){const root=files[row.available_exact_root_copy.path];if(!root||root.git_blob!==row.available_exact_root_copy.git_blob)throw Error("Helper source identity");files[row.required_path]={...root,path:row.required_path};}
 put("reference/helper_alias_repair1/Root_static_defect.json",i.defectRaw);
 put("reference/helper_alias_repair1/Root_closed_precompiler_failure.json",i.failureRaw);
 put("reference/helper_alias_repair1/accepted_previous_operations_review.json",i.priorReviewRaw);
 const closed={verification_commit:i.defect.closed_failure_verification,verification:desc("reference/helper_alias_repair1/Root_closed_precompiler_failure.json"),diagnosis_commit:i.defectCommit,diagnosis:desc("reference/helper_alias_repair1/Root_static_defect.json"),actual:clone(i.failure.actual),complete_custody:i.failure.complete_raw_custody,phase:i.failure.phase,compile_helper_invocations:i.failure.compile_helper_invocations,official_helper_invocations:i.failure.official_helper_invocations,new_target_compile_attempts:i.failure.new_target_compile_attempts,object:i.failure.object,original_requests:i.failure.original_requests,decoder_invocations:i.failure.decoder_invocations,archive_requests:i.failure.archive_requests,closed:i.failure.original_and_decoder_closed,masked_runtime_exception_message_available:false};
 const repair={schema:"p196-concrete21-helper-alias1-material-packaging-repair-v1",status:"INERT_EXACT_TWO_HELPER_ALIASES_PENDING_INDEPENDENT_REVIEW",kind:"EXACT_BOOTSTRAP_HELPER_PATH_ALIASES",parent_operations_commit:i.donorCommit,retained_parent_review:desc("reference/helper_alias_repair1/accepted_previous_operations_review.json"),closed_precompiler_scope:closed,helper_aliases:i.defect.missing_aliases.map(row=>({...desc(row.required_path),root_copy:desc(row.available_exact_root_copy.path)})),source_unchanged:true,source:pin("compile_source/Candidate110Concrete21Checkpoint.lean.txt"),new_Lean_edits:0,requirements_unchanged:true,original_fixed_input_paths:67,distinct_fixed_payloads:60,compile_protections:68,official_protections:90,new_restoration_paths:0,new_checkout_payloads:0,prior_branch:oldBranch,current_branch:newBranch,current_workflow_path:newWorkflow,package_path_unchanged:true,runtime_path_unchanged:true,staging_path_unchanged:true,fresh_hosted_root_guard_preserved:true,same_source_previously_not_compiled:true,old_original_or_decoder_allowances_reopened:false,actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_object:null,compiler_calls:0,kernel_calls:0,decoder_calls:0,original_requests:0,ref_mutations:0,source_only:true,execution_authorized:false,P196:"UNRESOLVED"};
 json("helper_alias_repair1.json",repair);
 replace("workflow.yml.draft",[
 {from:"Bool-projection repair1 compile",to:"Bool-projection repair1 helper-alias1 compile",count:1},
 {from:oldBranch,to:newBranch,count:1},
 {from:"research-41ada-candidate110-concrete21-bool-projection-repair1-compile",to:"research-41ada-candidate110-concrete21-bool-projection-repair1-helper-alias1-compile",count:2},
 {from:"p196-candidate110-concrete21-checkpoint-bool-projection-repair1-compile-",to:"p196-candidate110-concrete21-checkpoint-bool-projection-repair1-helper-alias1-compile-",count:1}
 ]);
 const contract=JSON.parse(old["owned_decoder/binding_contract.json"]);
 contract.branch=newBranch;contract.workflow_path=newWorkflow;
 contract.current_operational_repair=desc("helper_alias_repair1.json");
 contract.closed_precompiler_scope=closed;
 contract.current_decoder_algorithm_unchanged_from=i.donorCommit;
 contract.current_decoder_source_acceptance=desc("reference/helper_alias_repair1/accepted_previous_operations_review.json");
 json("owned_decoder/binding_contract.json",contract);
 const intake=JSON.parse(old["original_intake_contract.json"]);
 intake.branch=newBranch;intake.workflow_path=newWorkflow;
 intake.current_operational_repair=desc("helper_alias_repair1.json");
 intake.closed_precompiler_scope=closed;
 intake.current_scope_rule="A distinct first push on the helper-alias1 branch, after current source/decoder binding review. No prior original, decoder or failed job is reopened.";
 json("original_intake_contract.json",intake);
 const plan=clone(oldPlan);plan.branch=newBranch;plan.workflow_path=newWorkflow;
 plan.workflow_sha256=files["workflow.yml.draft"].sha256;
 plan.owned_decoder_contract_sha256=files["owned_decoder/binding_contract.json"].sha256;
 plan.bootstrap_helper_aliases=repair.helper_aliases;
 plan.current_operational_repair=desc("helper_alias_repair1.json");
 plan.closed_precompiler_scope=closed;
 plan.immediate_parent_operations={commit:i.donorCommit,review:desc("reference/helper_alias_repair1/accepted_previous_operations_review.json"),accepted_checks_replayed:0};
 plan.current_math_source_changed_from_parent_operations=false;
 plan.current_operational_repair_kind=repair.kind;
 plan.new_restoration_inputs_in_this_operational_repair=0;
 json("plan.json",plan);
 replace("run_first_compile.py",[{from:"PLAN_SHA = '"+H.pinText(old["plan.json"]).sha256+"'",to:"PLAN_SHA = '"+files["plan.json"].sha256+"'",count:1}]);
 const dispatch=JSON.parse(old["activation_dispatch_contract.json"]);dispatch.branch=newBranch;dispatch.workflow_path=newWorkflow;
 for(const r of dispatch.bindings)if(r.identity&&files[r.path])r.identity=pin(r.path);
 dispatch.current_operational_repair=desc("helper_alias_repair1.json");dispatch.previous_original_scopes_closed=true;
 json("activation_dispatch_contract.json",dispatch);
 const named=JSON.parse(old["metadata/named_dispatch_fields.json"]);
 named.bindings=clone(dispatch.bindings);named.source=desc("run_first_compile.py");json("metadata/named_dispatch_fields.json",named);
 const scope=JSON.parse(old["scope_and_acceptance_contract.json"]);scope.current_operational_repair=desc("helper_alias_repair1.json");scope.closed_precompiler_scope=closed;scope.current_math_source_changed_from_parent_operations=false;scope.helper_aliases=repair.helper_aliases;json("scope_and_acceptance_contract.json",scope);
 const boundary={schema:"p196-concrete21-helper-alias1-source-only-boundary-v1",status:"CURRENT_ALIAS_REPAIR_PENDING_INDEPENDENT_OPERATIONS_AND_DECODER_BINDING_REVIEW",source:repair.source,source_commit:plan.compile_preparation_commit,source_API_commit:plan.source_api_review_commit,source_Root_API_commit:plan.source_Root_API_commit,donor_operations_commit:i.donorCommit,accepted_dependencies:19,total_closure:20,endpoint_count:5,protected_paths:67,distinct_payloads:60,compile_protections:68,official_protections:90,checkout_payloads:39,checkout_bytes:921388,checkout_maximum_bytes:218799,checkout_tree:plan.checkout_payload_tree,new_restoration_paths:0,new_helper_aliases:2,source_changed:false,current_branch:newBranch,current_workflow_path:newWorkflow,closed_precompiler_scope:closed,prior_mathematical_failure_scope:plan.prior_failed_scope,current_operational_repair:desc("helper_alias_repair1.json"),actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_object:null,actual_compile_receipt:null,actual_kernel_receipt:null,actual_axiom_receipt:null,compiler_calls:0,kernel_calls:0,decoder_calls:0,producer_calls:0,original_requests:0,archive_reads:0,ref_mutations:0,execution_authorized:false,full_kernel_acceptance:false,unpublished_old_draft_supports_available:false,old_reported_717_comparisons_replayed:0,P196:"UNRESOLVED"};json("source_only_boundary.json",boundary);
 json("metadata/helper_alias_repair1_program_derivations.json",{schema:"p196-concrete21-helper-alias1-program-delta-v1",parent_commit:i.donorCommit,derivatives:journals,program_files_changed:2,exact_operations:journals.reduce((n,x)=>n+x.operation_count,0),exact_substitutions:journals.reduce((n,x)=>n+x.substitutions,0),source_program_invocations:0,old_validator_replays:0});
 put("README.md","# Concrete21 exact helper-alias repair1\n\nThis inert operations successor adds the two exact bootstrap helper aliases required by the unchanged restorer. The mathematical source, all19 accepted dependency pairs, all67 fixed restoration paths,39 checkout bodies,68 compile protections and90 same-object verification protections retain their accepted identities.\n\nThe earlier Bool-repair1 hosted attempt failed during restoration before any new-source compilation. Its complete custody and closed1original/1decoder scope are retained in `helper_alias_repair1.json`. The masked exception message is not reconstructed. Root's separate source diagnosis establishes the missing helper paths as a definite packaging blocker.\n\nThe new helper-alias1 branch and workflow identify a distinct first push. The compiler harness, restorer, installer, dependency guard, same-object helper/wrapper, bounded37-role producer and decoder remain byte-identical. Only the workflow label/branch/artifact names and the coordinator's exact plan digest change in executable source. Runtime and staging path literals remain unchanged; the existing fresh-hosted-root guard is preserved and requires a fresh host.\n\nAll prior source/operations evidence is retained. Historical rebuild records describe the accepted Bool-repair1 donor; the immediate derivative record is `metadata/helper_alias_repair1_program_derivations.json`. No completed source validator, proof, compiler, original or decoder is replayed by this preparation. Current execution/source/run/job/object fields remain null. Root owns independent-review adoption, activation and any later single original intake. P196 remains unresolved.\n");
 return {files,raw,changed,journals,plan,contract,intake,repair,boundary,dispatch,named,oldPlan,history,newBranch,newWorkflow,source_manifest_parent:i.manifest};
}