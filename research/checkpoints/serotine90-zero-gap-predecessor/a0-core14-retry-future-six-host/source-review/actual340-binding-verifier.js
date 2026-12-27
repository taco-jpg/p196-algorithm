function verifyA0RetryActual340Binding(input,U) {
 const checks=[],expect=(id,ok,detail)=>{if(!ok)throw Error(id+": "+detail);checks.push({id,status:"PASS",detail});};
 const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes)),
       eq=(a,b)=>U.equalLosslessValues(a,b),
       pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256}),
       parse=r=>U.parseLosslessJSON(r).value;
 expect("input-boundary",input.schema==="p196-a0-retry-actual340-binding-input-v1" &&
        Object.values(input.operations).every(v=>v===0),"Only saved Git source/data are used; no original, native, reference or old-suite operation.");
 for(const[n,d]of Object.entries(input.genuine))
   expect("original-"+n,eq(id(d.raw),pin(d.record)),"The complete original saved body matches its exact authenticated identity.");
 const R=JSON.parse(input.genuine.review.raw),X=parse(input.genuine.raw_index.raw),A=parse(input.genuine.attempt.raw);
 const G=parse(input.generic_index.raw);
 expect("generic-index",eq(id(input.generic_index.raw),pin(input.generic_index.record)) &&
        input.generic_index.record.computed_git_blob==="3aa3dea931ba908dd95050d28aec8f1aa036d6b3",
        "The complete predecessor index is the exact sealed111-check generic packet.");
 const D=input.delta;
 expect("generic-runtime-predecessors",D.files.every(f=>{
   const row=G.publication.find(r=>r.path===f.path);
   return row&&eq(row.record,f.before.record);
 }) && input.generic_spec.raw===D.files.find(f=>f.path.endsWith("/host-spec.json")).before.body,
        "All five changed files begin at exact selected generic publication bodies.");
 expect("delta-count",D.full_pairs===5 && D.files.length===5 && D.stages===7 && D.positions===8 &&
        D.runtime_semantic_changes===0 && D.component_changes===0,"Five whole runtime-control pairs with seven stages/eight exact positions, no native semantic change.");
 for(let i=0;i<D.files.length;i++){
   const f=D.files[i];let text=f.before.body;
   expect("pair"+i+"-identity",eq(id(text),f.before.record)&&eq(id(f.after.body),f.after.record),"Complete before/after bodies are retained.");
   for(const s of f.stages){
     if(!eq(id(text),s.before)||s.offset_units!=="UTF16_CODE_UNITS")throw Error("stage before");
     let pp=[],p=0;
     while((p=text.indexOf(s.old,p))>=0){pp.push(p);p+=s.old.length;}
     if(!eq(pp,s.positions))throw Error("span positions");
     for(const at of pp.slice().reverse())text=text.slice(0,at)+s.new+text.slice(at+s.old.length);
     if(!eq(id(text),s.after))throw Error("stage after");
   }
   expect("pair"+i+"-forward",text===f.after.body,"All exact changed spans reproduce the selected body.");
   for(const s of f.stages.slice().reverse()){
     const pp=s.positions.map((v,j)=>v+j*(s.new.length-s.old.length));
     for(const at of pp.slice().reverse()){
       if(text.slice(at,at+s.new.length)!==s.new)throw Error("reverse span");
       text=text.slice(0,at)+s.old+text.slice(at+s.new.length);
     }
   }
   expect("pair"+i+"-reverse",text===f.before.body,"The complete generic predecessor is recovered losslessly.");
 }
 const byName=n=>{const a=D.files.filter(f=>f.path.endsWith(n));if(a.length!==1)throw Error("file "+n);return a[0];};
 const hf=byName("/a0_retry_host.py"),sf=byName("/host-spec.json"),qf=byName("/compact_companion.py"),
       wf=byName("/workflow.inactive.yml"),af=byName("/run-activation.json");
 const S=parse(sf.after.body),B=parse(sf.before.body),act=parse(af.after.body),oldAct=parse(af.before.body);
 expect("genuine-root-record",input.genuine.review.record.computed_git_blob==="8fe8e88242adb9d5102a4c6f8067808c988e3c53" &&
        R.status==="FULL_SIX_FAILED_FIRST_MODULE_COMPLETED_PENDING_INDEPENDENT_PREFIX_ADMISSION",
        "Use the actual Root failure/custody review, retaining its first-module review qualification.");
 expect("physical-parent-tuple",["source_commit","base_commit","run_id","job_id","attempt"].every(k=>S.parent[k]===R[k] &&
        S.parent[k]===X[k] && S.parent[k]===A[k]) && S.parent.source_commit==="1c9bcbb02c864a56c7e89a0348f36eda18a582fc" &&
        S.parent.run_id===52071062033 && S.parent.job_id===161005779290 && S.parent.attempt===1,
        "Actual source/base/run/job/attempt join across genuine saved records.");
 const art=id=>{const a=R.artifacts.find(v=>v.id===id);if(!a)throw Error("artifact");return{id:a.id,bytes:a.size_in_bytes,sha256:a.digest.replace(/^sha256:/,"")};};
 expect("sole-companion",eq(S.parent.artifact,art(17961220286)) && S.parent.artifact.bytes===699252220 &&
        S.parent.artifact.sha256==="46e2f0c974f0b8447433bbe615a44e763bd5f8ceed87f7d37ff9dc1deceb683d" &&
        !S.forbidden_artifact_ids.includes(S.parent.artifact.id),"The new companion is the sole one-shot parent endpoint, distinct from all closed originals.");
 expect("primary-qualification",eq(S.parent.primary_artifact,art(17960578203)) &&
        S.parent.primary_artifact.id!==S.parent.artifact.id && S.parent.primary_artifact.bytes===2046424918,
        "The preserved primary metadata is distinct from the only downloadable companion.");
 expect("manifest-identity",eq(S.parent.manifest_record,pin(R.companion_signal.manifest_record)) &&
        S.parent.manifest_record.bytes===94753 &&
        S.parent.manifest_record.computed_git_blob==="f586b67251ef948718c8ff3305405717714c474f",
        "Exact artifact-only manifest identity is bound without a false body readback.");
 expect("binding-identity",eq(S.parent.primary_binding_record,pin(R.custody_signal.binding_record)) &&
        S.parent.primary_binding_record.bytes===176223 &&
        S.parent.primary_binding_record.computed_git_blob==="95205b6724b969edea56065615ba4886129cc58b",
        "Exact complete primary-binding identity is bound; its body is still artifact-only.");
 expect("inventory-counts",S.parent.selected_existing_files===274 && S.parent.regular_files===275 &&
        S.parent.total_uncompressed_bytes===699158446 && S.parent.primary_payload_files===624 &&
        S.parent.selected_existing_files===R.companion_signal.selected_existing_files &&
        S.parent.regular_files===R.companion_signal.regular_files_including_manifest &&
        S.parent.total_uncompressed_bytes===R.companion_signal.total_bytes_including_manifest &&
        S.parent.primary_payload_files===R.custody_signal.files,
        "All observed selected/regular/expanded/primary counts are preserved exactly.");
 expect("observed-whole-custody",R.custody_signal.status==="COMPLETE_OUTPUT_INVENTORY" &&
        R.custody_signal.custody_errors===0 && R.custody_signal.unverified_files===0 &&
        eq(R.custody_signal.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1}),
        "The genuine parent custody signal reports complete inventory and its measured1/1/1 current336 intake.");
 expect("failed-batch",S.parent.observed_host_status===R.companion_signal.original_host_status &&
        S.parent.observed_host_status==="FAILED_NO_FULL_SIX_MODULE_ACCEPTANCE" &&
        S.parent.observed_attempt_present===true && S.parent.observed_attempt_status===A.status &&
        A.failure!==null && X.full_six_acceptance===false,
        "The failed six batch remains failed, independently of its completed first module.");
 expect("actual-attempt",eq(S.parent.observed_native_attempt_record,input.genuine.attempt.record) &&
        input.genuine.attempt.record.bytes===32512 &&
        X.raw_files.some(r=>r.member==="attempt-result.json"&&eq(pin(r.record),input.genuine.attempt.record)),
        "The genuine complete attempt is present and byte-pinned.");
 expect("absent-full-acceptance",S.parent.observed_acceptance_present===false &&
        S.parent.observed_acceptance_record===null && S.parent.observed_acceptance_status===null &&
        !X.raw_files.some(r=>r.member==="original18-six-acceptance.json"),
        "No full-six acceptance receipt is synthesized or inferred from a partial prefix.");
 const first=R.first_completed.module,accepted=A.accepted_fresh_modules[first];
 expect("passed-prefix-preserved",Object.keys(A.accepted_fresh_modules).length===1 &&
        first==="P196.Actual196NongrowthAdjacency.ZeroGapOriginal88SelectedSixthOne" &&
        accepted && R.first_completed.stages.length===3 && R.first_completed.stages.every(s=>s.status==="PASS") &&
        R.first_completed.stages.map(s=>s.stage).join(",")==="01-compile,02-replay,03-audit",
        "The individually completed first source/replay/audit is retained rather than called a failed object.");
 expect("passed-object-identity",eq(S.parent_binding_evidence.first_completed.object,pin(R.first_completed.object)) &&
        S.parent_binding_evidence.first_completed.object.bytes===7346752 &&
        S.parent_binding_evidence.first_completed.object.computed_git_blob==="a0f9489199e3d01d86f79616db1fadb7b2676c3b" &&
        S.parent_binding_evidence.first_completed.object.sha256==="68d75463ff0f7643277538a78cf18d208298425b6b5e476b53a0acfabb2bda61",
        "The observed first object remains exactly identified; binary acquisition is not claimed.");
 expect("prefix-transport-no-credit",S.parent_binding_evidence.first_completed.installed_into_A0===0 &&
        S.parent_binding_evidence.first_completed.transport_preserved_in_complete_primary_and_bounded_companion===true &&
        S.parent_binding_evidence.first_completed.status_qualification===R.first_completed.root_admission &&
        eq(S.companion.preserved_parent_current_prefixes,B.companion.preserved_parent_current_prefixes),
        "Complete first-source/audit/object/stage custody is carried outside A0; independent prefix admission is not fabricated.");
 const PA=JSON.parse(input.genuine.prefix_root_admission.raw);
 const PI=JSON.parse(input.genuine.prefix_peer_index.raw);
 const CP=S.parent_binding_evidence.current_prefix_admission;
 expect("later-scoped-admission",input.genuine.prefix_root_admission.record.computed_git_blob==="24d3ab423614ade19f24ca943eb0e5c89e7de90a" &&
        PA.status==="ROOT_SCOPED_ONE_MODULE_FULL18_NATIVE_ACCEPTANCE" &&
        PA.full_six_accepted===false && PA.canonical_replay_key===null && PA.canonical_ledger_written===false &&
        ["source_commit","base_commit","run_id","job_id","attempt"].every(k=>PA.execution[k]===S.parent[k]),
        "Later genuine Root admission applies only to the completed first module; outer batch failure and absent ledger remain explicit.");
 expect("later-independent-link",PA.independent_index===input.genuine.prefix_peer_index.record.computed_git_blob &&
        PA.independent_review===input.genuine.prefix_peer_review.record.computed_git_blob &&
        PA.independent_checks==="b60c361bea1decd705c73cd9644b1ccac69f429b" &&
        PA.independent_check_count===80 && PI.checks_passed===80 &&
        eq(CP.root_admission,input.genuine.prefix_root_admission.record) &&
        eq(CP.independent_index,input.genuine.prefix_peer_index.record) &&
        eq(CP.independent_review,input.genuine.prefix_peer_review.record),
        "The exact completed independent80 and Root one-module admission are source-bound; their verifier is not replayed.");
 expect("accepted-prefix-same-object",CP.module===first && CP.status===PA.status &&
        eq(CP.source,PA.source) && eq(CP.audit,PA.audit) &&
        CP.explicit_arguments===18 && eq(CP.successful_stages,PA.successful_stages) &&
        CP.object.bytes===PA.object.size && CP.object.computed_git_blob===PA.object.git_blob &&
        CP.object.sha256===PA.object.sha256 && eq(CP.object,S.parent_binding_evidence.first_completed.object) &&
        CP.original_context.objects===29 && CP.original_context.files===84 &&
        CP.installed_into_A0===0 && CP.rerun_in_A0===false && CP.outer_batch_accepted===false,
        "The admitted full18 source/audit/object and three originals are preserved outside A0 core25; failed336 and other six objects gain no admission.");
 expect("genuine-failed-next-cell",R.failure.stage==="04-compile" && R.failure.stage_result_process===null &&
        R.failure.context_after===null && R.failure.timed_out===false && R.failure.stages_after_failure===0,
        "Actual missing stage result/context and diagnostic failure are preserved without reconstruction.");
 expect("old-log-count-honest",eq(S.parent_binding_evidence.original_collection,R.original_collection) &&
        R.original_collection.physical_endpoint_requests==="UNKNOWN_1_OR_2" &&
        R.original_collection.collection_attempts===2 &&
        R.original_collection.confirmed_successful_recovery_reads===1,
        "Lost first LOG outcome remains unknown1or2 physical requests, not a false measured two.");
 expect("unacquired-bodies",S.parent_binding_evidence.body_state.manifest==="ARTIFACT_ONLY_NOT_FETCHED" &&
        S.parent_binding_evidence.body_state.primary_binding==="ARTIFACT_ONLY_NOT_FETCHED" &&
        S.parent_binding_evidence.body_state.companion_archive==="UNREQUESTED_ROOT_RESERVED" &&
        R.future_parent.endpoint_requests===0 && R.future_parent.storage_requests===0,
        "No original companion, manifest or binding body is fetched during source preparation.");
 expect("root-custody-pin",S.parent.root_custody_review===input.genuine.review.record.computed_git_blob &&
        eq(S.parent_binding_evidence.root_failure_custody_review,input.genuine.review.record) &&
        eq(S.parent_binding_evidence.raw36_index,input.genuine.raw_index.record),
        "The exact Root custody and raw original index supply the new parent metadata.");
 for(const[a,k]of [["actual_selector_record","selector"],["actual_producer_controller_record","host"],
                  ["actual_producer_spec_record","spec"],["actual_producer_workflow_record","inactive_workflow"]])
   expect("producer-pin-"+k,eq(S.parent[a],S.producer_reference[k])&&eq(S.producer_reference[k],B.producer_reference[k]),
          "The actual direct producer uses the same reviewed complete source record.");
 const allowed=new Set(["parent","skeleton","future","parent_binding_evidence"]);
 expect("no-unrelated-spec-changes",Object.keys(B).filter(k=>!allowed.has(k)).every(k=>eq(B[k],S[k])) &&
        Object.keys(S).every(k=>k in B||k==="parent_binding_evidence"),
        "Only actual parent authority and its evidence are added to the generic specification.");
 expect("component-and-budget-literal",eq(S.component,B.component)&&eq(S.source_files,B.source_files)&&
        eq(S.native_limits,B.native_limits)&&eq(S.preparation_limits,B.preparation_limits)&&
        eq(S.strict_input_selection,B.strict_input_selection)&&
        S.component.prior_budget.aggregate_debit.wall_seconds===11&&
        S.component.prior_budget.cumulative_native_group_caps.wall_seconds===1200,
        "All eight A0 component files, core25 context, 11/11 debit and finite controls stay unchanged.");
 expect("host-pin-only",hf.stages.length===1 && hf.stages[0].old===id(sf.before.body).computed_git_blob &&
        hf.stages[0].new===id(sf.after.body).computed_git_blob,
        "No host semantic change: only its exact specification identity is rebound.");
 expect("selector-pin-only",qf.stages.length===1 &&
        qf.stages[0].old==="HOST = "+JSON.stringify(id(hf.before.body)) &&
        qf.stages[0].new==="HOST = "+JSON.stringify(id(hf.after.body)),
        "No selector semantic change: only the exact host record is propagated.");
 expect("workflow-pin-only",wf.stages.length===3&&wf.stages.every(s=>/^[0-9a-f]{40}$/.test(s.old)&&/^[0-9a-f]{40}$/.test(s.new)),
        "Only three dependent SHA pins change in the unchanged bounded workflow.");
 expect("current-unbound",act.state==="INACTIVE_SOURCE_ONLY" &&
        ["base_commit","root_host_review","fresh_carrier_clearance"].every(k=>act[k]===null) &&
        ["base_commit","source_commit","run_id","job_id","attempt","artifact_id","binding_record","root_host_review","fresh_carrier_clearance"].every(k=>S.future[k]===null),
        "New A0 current execution/review/clearance/output remain NULL.");
 expect("activation-parent-only",act.parent_artifact_id===S.parent.artifact.id &&
        act.controller_git_blob===id(hf.after.body).computed_git_blob &&
        act.spec_git_blob===id(sf.after.body).computed_git_blob &&
        act.selector_git_blob===id(qf.after.body).computed_git_blob &&
        act.workflow_git_blob===id(wf.after.body).computed_git_blob &&
        Object.keys(oldAct).length===Object.keys(act).length,
        "Inactive activation binds the observed parent and selected source pins, without dispatch.");
 expect("readiness-qualification",S.skeleton.actual_parent_authority_bound===true &&
        S.skeleton.adapter_logic_complete===true &&
        S.parent_binding_evidence.new_current_execution===null &&
        S.parent_binding_evidence.original_endpoint_requests_by_this_preparation===0,
        "Ready source logic still requires full future byte authentication and current activation authority.");
 return {schema:"p196-a0-retry-actual340-binding-checks-v1",status:"PASS_SOURCE_ONLY_ACTUAL_PARENT_BOUND_CURRENT_UNBOUND",
   checks_passed:checks.length,checks,selected:Object.fromEntries([["host",hf],["spec",sf],["selector",qf],["workflow",wf],["activation",af]].map(([n,f])=>[n,id(f.after.body)])),
   inverse:{pairs:5,stages:7,positions:8},generic_suite_rerun:0,old_component_suites:0,
   component_authorship_disclosed:true,archive_requests:0,native_runs:0,ref_mutations:0,
   current_success_fixture:null,qualification:"Only the actual340 companion is bound for a future one-shot custody intake. Batch failure and completed first-module evidence stay exact; A0 restores only core25/60. The current A0 execution remains inactive and unobserved."};
}

