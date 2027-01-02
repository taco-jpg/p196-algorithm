function buildCurrent16Budget(I){
 const n=6,immutable=I.immutable.total;
 const calc=entries=>({entries,project_native_processes_maximum:3*entries,controller_artifacts_maximum:3+2*entries,normal_GETs:immutable+4+13+3*entries+(3+2*entries),conservative_GETs:immutable+4+146+3*entries+3*(3+2*entries)});
 const stages=new Map();
 for(let mask=0;mask<4**n;mask++){let m=mask,go=true,entered=0,processes=0,status=[];for(let i=0;i<n;i++){const s=m%4;m=Math.floor(m/4);if(!go){status.push("UNENTERED_BLOCKED");continue;}entered++;processes+=Math.min(s+1,3);status.push(["COMPILE_REJECTED","CHECKER_REJECTED","IMPORTED_REJECTED","PASS"][s]);if(s<3)go=false;}
 const key=status.join("|"),row=stages.get(key)||{status,multiplicity:0,project_processes:processes,...calc(entered)};row.multiplicity++;stages.set(key,row);}
 const patterns=[...stages.values()],cuts=Array.from({length:7},(_,entered)=>({...calc(entered),unentered:6-entered}));
 if(patterns.reduce((n,r)=>n+r.multiplicity,0)!==4096||patterns.some(r=>r.controller_artifacts_maximum>15||r.project_processes>18||r.conservative_GETs>600))throw Error("budget");
 const providers=I.providers.accepted_pairs.concat(I.providers.compiled_proof_providers);
 return {schema:"ENV_H10_PART04_PART09_CURRENT16_FINITE_BUDGET_V1",controller:I.controller,source_count:6,copy_count:16,selected_edges:I.catalog.selected_target_dependencies,archive_donors:0,
 limits:{per_process_seconds:1200,address_space_bytes:8589934592,threads:1,cohort_budget_seconds:19800,job_timeout_seconds:21600,artifact_controller_cap:15,artifact_total_cap:16,request_cap:750,entry_request_reserve:150,binding_wait_seconds:600,binding_max_polls:20,response_bytes:8388608},
 immutable_GETs:I.immutable,actual_run_metadata_GETs:4,binding_wait_GETs:{normal_owner:1,normal_contents:6,normal_creation_commits:6,normal_total:13,maximum_owner:20,maximum_contents:120,maximum_creation_commits:6,maximum_total:146},
 entered_target_GETs:{per_target:3,maximum_total:18},artifacts:{probe:1,context:1,compile_per_target:1,result_per_target:1,final:1,controller_maximum:15,fallback:1,total_maximum:16,normal_metadata_GETs:15,maximum_metadata_GETs:45,upload_retries:0},
 normal_all_PASS_GETs:calc(6).normal_GETs,conservative_all_entered_GETs:calc(6).conservative_GETs,maximum_project_processes:18,probe_processes:2,
 maximum_target_reserve_seconds:5260,final_preservation_reserve_seconds:1010,entry_cutoff_seconds_after_actual_job_start:13530,
 stage_pattern_count:4096,distinct_effective_stage_outcomes:patterns,cutoff_prefixes:cuts,
 transport_payloads:{largest_retained_payload_bytes:4623361,conservative_largest_blob_JSON_response_bytes:6172676,maximum_JSON_response_bytes:8388608,total_source_bytes:providers.reduce((n,r)=>n+r.source.bytes,0),total_payload_bytes:providers.reduce((n,r)=>n+r.transport.payload.bytes,0),total_decoded_object_bytes:providers.reduce((n,r)=>n+r.object.bytes,0),bounded_zlib_objects:1,raw_Git_objects:15},
 completion_guaranteed:false,qualification:"Six fresh exact sources over sixteen copies. The existing 13530-second entry cutoff and 5260+1010 reserves remain. Eighteen worst-case project stages exceed the cohort duration, so later targets may remain unentered. No cap increase, accepted rebuild, or guarantee of complete cohort execution.",
 immutable_cache_note:"79 unique cached/once metadata identities, 16 source reads, 16 retained payload reads, and 6 uncached current14-controller reads. The common two-result validator is called for Part02 and Part03 during preflight, hydration qualification, and per-provider restoration. Historical Part01 raw texts use H10_UTF8_CACHE. No original job/archive endpoint."};
}
