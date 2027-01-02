function buildCurrent8Budget(controller, providers, policy, H) {
const check=(x,m)=>{if(!x)throw Error(m);};
check(controller.includes('if len(PROVIDER_PINS) != 8 or len(INITIAL_PROVIDER_MODULES) != 8:'),"hydration8");
check(controller.includes('if len(INITIAL_PROVIDER_MODULES) != 8:'),"wait8");
check(controller.includes('if len(TARGETS) != 2 or len(TARGET_SPECS) != 2:'),"subjects2");
check(controller.includes('if len(ids) > len(TARGET_SOURCES) or len(ids) != len(set(ids))'),"dynamic admission2");
check(controller.includes('target_reserve = 3 * 1200 + 2 * upload + 120 + 120 + 3 * 120'),"three guard reserves");
check(policy.per_native_guard_metadata_seconds===60&&Object.keys(policy.pins).length===14,"guard and custody count");
const rows=[...providers.accepted_pairs,...providers.compiled_proof_providers];
const immutable={source_catalog:1,provider_catalog:1,canonical_authorities:7,standard_catalog:1,nonproject_probe_sources:2,copied_sources:8,copied_payloads:8,Core_physical_texts:3,CausalSupport_physical_texts:4,original_zero_entry_texts:14,Core_and_Support_original_qualifications_embedded_no_GETs:true,total:49};
const metadata={run:1,activation_commit:1,preflight_live_owner:1,actual_jobs:1,preserved_Observation_original_live_read:1,current_path_absence_reads:2,total:7};
const wait={normal_owner:1,normal_contents:2,normal_creation_commits:2,normal_total:5,maximum_owner:20,maximum_contents:40,maximum_creation_commits:2,maximum_total:62};
const artifacts=n=>3+2*n;
const entryCost=(entered,stages=3)=>entered===0?0:entered===1?3:3+4+4*stages;
const req=(n,stages=3)=>({normal_GETs:49+7+5+entryCost(n,stages)+artifacts(n),conservative_GETs:49+7+62+entryCost(n,stages)+3*artifacts(n)});
const outcomes=Array.from({length:4},(_,mask)=>{const choices=[!!(mask&1),!!(mask&2)],entered=[true,choices[0]],passes=[choices[0],choices[0]&&choices[1]],n=entered.filter(Boolean).length;return{mask,pass_choices:choices,entered,effective_passes:passes,entries:n,project_native_processes_maximum:3*n,...req(n),controller_artifacts:artifacts(n)};});
const stagePatterns=Array.from({length:16},(_,pattern)=>{const s=[pattern%4,Math.floor(pattern/4)],entered=[true,s[0]===3],n=entered.filter(Boolean).length,processes=Math.min(s[0]+1,3)+(entered[1]?Math.min(s[1]+1,3):0),labels=["COMPILE_REJECTED","CHECKER_REJECTED","AUDIT_REJECTED","FULL_PASS"];return{pattern,stages:s,entered,effective_status:[labels[s[0]],entered[1]?labels[s[1]]:"UNENTERED_BLOCKED"],project_processes:processes,...req(n,Math.min(s[1]+1,3)),controller_artifacts:artifacts(n)};});
const maxPayload=Math.max(...rows.map(p=>p.transport.payload.bytes)),largestEvidence=Math.max(1199333,...Object.values(policy.pins).map(p=>p.bytes),1029039);
const b={schema:"ENV_PREBADGE_GEOMETRY_OBSERVATION_CURRENT8_FINITE_BUDGET_V1",controller:H(controller),source_count:2,selected_edges:[[2,1]],copy_count:8,archive_donors:0,
limits:{per_process_seconds:1200,address_space_bytes:8589934592,threads:1,cohort_budget_seconds:19800,job_timeout_seconds:21600,artifact_controller_cap:15,artifact_total_cap:16,request_cap:750,entry_request_reserve:150,binding_wait_seconds:600,binding_max_polls:20,response_bytes:8388608},
immutable_GETs:immutable,actual_run_metadata_GETs:metadata,binding_wait_GETs:wait,
entered_target_GETs:{fresh_Geometry:3,continued_Observation_initial:4,each_Observation_preprocess_guard:4,maximum_guard_count:3,maximum_total:19,original_custody_cache_no_repeated_GETs:true},
artifacts:{probe:1,context:1,compile_per_target:1,result_per_target:1,final:1,controller_maximum:7,fallback:1,total_maximum:8,normal_metadata_GETs:7,maximum_metadata_GETs:21,upload_retries:0},
normal_all_PASS_GETs:87,conservative_all_entered_GETs:158,maximum_project_processes:6,probe_processes:2,
actual_continuation_guard_seconds:60,reserved_continuation_guard_seconds:120,maximum_guard_reserve_seconds:360,
maximum_target_reserve_seconds:5620,final_preservation_reserve_seconds:1010,entry_cutoff_seconds_after_actual_job_start:13170,
transport_payloads:{largest_retained_payload_bytes:maxPayload,conservative_largest_copied_payload_base64_JSON_response_bytes:4*Math.ceil(maxPayload/3)+8192,maximum_JSON_response_bytes:8388608,total_source_bytes:rows.reduce((n,p)=>n+p.source.bytes,0),total_payload_bytes:rows.reduce((n,p)=>n+p.transport.payload.bytes,0),total_exact_decoded_object_bytes:rows.reduce((n,p)=>n+p.object.bytes,0),bounded_zlib_objects:rows.filter(p=>p.transport.kind==="BOUNDED_ZLIB_GIT").length,raw_Git_objects:rows.filter(p=>p.transport.kind==="RAW_GIT").length,largest_current_evidence_text_bytes:largestEvidence},
outcome_masks:outcomes,stage_patterns:stagePatterns,cutoff_prefixes:Array.from({length:3},(_,entered)=>({entered,unentered:2-entered,project_processes_maximum:3*entered,...req(entered),controller_artifacts:artifacts(entered)})),
qualification:"Exact two-subject dependency2<-1. Original fourteen custody texts use the existing immutable cache. Embedded Core/Support original proof records add no network requests. Repeated original and current live binding checks are counted separately. The87 normal/158 conservative GETs and7 controller artifacts plus1 fallback fit unchanged750/150 and15/16 limits. Three actual60-second continuation guards retain the existing conservative3*120 reserve; no process/runtime limit increases. This is finite static accounting, not executed Python or native performance evidence."};
check(b.transport_payloads.conservative_largest_copied_payload_base64_JSON_response_bytes<8388608,"payload cap");
check(158+150<750&&8<16&&5620+1010+13170===19800,"all fixed caps");
return b;
}