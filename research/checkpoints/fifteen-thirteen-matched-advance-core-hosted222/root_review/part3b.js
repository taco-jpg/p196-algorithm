function root222ReviewPart3b() {
 if(!load("root222_root_control_part3a_complete"))throw Error("Part3a incomplete");
 const F=load("root222_controller_files"),D=load("root222_controller_descriptor"),B=load("root219_controller_files"),checks=load("root222_root_control_checks");
 const canonical=v=>v===undefined?"<undefined>":JSON.stringify(v,(_,x)=>x&&typeof x==="object"&&!Array.isArray(x)?Object.fromEntries(Object.keys(x).sort().map(k=>[k,x[k]])):x);
 const eq=(a,b)=>canonical(a)===canonical(b);
 function check(name,ok,detail){const r={name,pass:!!ok};if(detail!==undefined)r.detail=detail;checks.push(r);store("root222_root_control_checks",checks);if(!ok)throw Error(name);}
 const I=JSON.parse(F["INPUT_BINDINGS.json"]),A=JSON.parse(F["ACTIVATION.TEMPLATE.json"]),M=JSON.parse(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),BM=JSON.parse(B["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),J=JSON.parse(F["ACCEPTED_OBJECT_IDENTITIES_49.json"]),S=JSON.parse(F["STANDARD_LIBRARY_PINS.json"]),P=JSON.parse(F["PRESERVED_HISTORY.json"]),BP=JSON.parse(B["PRESERVED_HISTORY.json"]),r=F["HOSTED_RUNNER.py"];
 check("Manifest all47 complete original rows",M.objects.length===47&&BM.objects.length===47);
 for(let k=0;k<M.objects.length;k++)check("Exact admitted object and ordered transport "+M.objects[k].module,eq(M.objects[k],BM.objects[k]));
 check("Exactly95 original carrier parts",M.objects.reduce((n,o)=>n+o.parts.length,0)===95);
 check("Recorded49 complete identities unchanged",J.objects.length===49&&F["ACCEPTED_OBJECT_IDENTITIES_49.json"]===B["ACCEPTED_OBJECT_IDENTITIES_49.json"]);
 check("Runtime1471 standard objects unchanged",S.files.length===1471&&F["STANDARD_LIBRARY_PINS.json"]===B["STANDARD_LIBRARY_PINS.json"]);
 for(const p of ["PUBLIC_EVIDENCE_EXPORT.py","reference/SHARED_LEAF_FAILURE_EXCERPT.py","reference/approved_helper/ROOT_INDEPENDENT_HELPER_REVIEW.json","accepted207/ROOT_COMPONENT_ADMISSION.json","accepted207/LEAN_VERIFICATION.redacted.json","accepted207/OBJECT_TRANSPORT.json","accepted207/PROVIDER_CARRIER_DATA_BINDING.json","accepted207/source/OneEightLow111FifteenNineRepeatLower.lean.txt","history/actual215/ORIGINAL_FAILED_CONTROL_RECEIPT.json","history/actual215/ROOT_COUNT_CORRECTION_REVIEW.json"])check("Whole unchanged accepted authority or opaque history "+p,F[p]===B[p]);
 const countsText=['len(recorded) == 49','len(SELECTED_PROVIDERS) == 47','len(carriers) == 47','len(self.provider_paths) == 47','len(self.report["restored_accepted_objects"]) == 47','"accepted_modules": 47'];for(const q of countsText)check("Direct live count "+q,r.includes(q));
 check("Six count joins bind declared provider scopes",I.provider_selection.selected47.length===47&&I.provider_selection.recorded_identity_count===49&&I.provider_selection.total_object_bytes===90977656&&A.provider_restoration.accepted_modules===47);
 check("No unresolved dependencies",M.unresolved.length===0&&I.provider_selection.unresolved.length===0);
 const limits={memory_bytes:8589934592,cpu_seconds:600,wall_seconds:600,stack_bytes:67108864,output_file_bytes:67108864,tooling_file_bytes:536870912,cpu_count:1};
 check("Exact measured resource constraints",eq(A.limits,limits)&&eq(I.resources,limits)&&A.runner_budget_seconds===750&&I.final_reserve_seconds===30&&I.job_minutes===14);
 check("Disabled fresh authority remains unset",A.enabled===false&&["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task"].every(k=>A[k]===null)&&Object.values(I.authority).every(v=>v===null));
 check("Owned branch and dedicated packet",A.expected_branch==="p196-custody/f86-v163-recovery"&&I.proposed_root===D.proposed_root&&I.proposed_workflow===D.workflow_destination);
 check("Original history event prefix preserved",eq(P.events.slice(0,BP.events.length),BP.events)&&P.events.length===BP.events.length+3);
 check("Historical lower bound matches latest closed Root ledger",P.latest_observation.known_lower_bound_seconds===load("root198_current_known_lower_bound")&&I.accounting.latest_observed_known_lower_bound===load("root198_current_known_lower_bound"));
 check("Permanent70705 unknown survives",P.latest_observation.exact_total_seconds===null&&P.latest_observation.old70705==="INTERRUPTED_UNKNOWN"&&P.latest_observation.unknown_remainder==="UNQUANTIFIED"&&I.accounting.exact_total===null);
 check("No current accounting authority manufactured",I.accounting.fresh_activation_known_lower_bound===null&&P.latest_observation.fresh_activation_known_lower_bound_seconds===null);
 check("All author-reported execution counters zero",Object.values(I.execution).every(v=>v===0));
 store("root222_root_control_part3b_complete",true);return{current_pass:checks.length,fail:0,provider_scope_and_authority:true};
}
