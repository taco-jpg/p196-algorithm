function buildCausalFourFiniteBudget(controller,providers,catalog,mod11Policy){
 const n=catalog.sources.length,copy=[...providers.accepted_pairs,...providers.compiled_proof_providers],edges=catalog.selected_target_dependencies;
 if(n!==4||copy.length!==12||providers.accepted_pairs.length!==10||providers.compiled_proof_providers.length!==2)throw Error("Exact four/twelve budget scope");
 const pins=Object.values(mod11Policy.pins),authorities=Object.values(providers.authorities),pinnedIDs=new Set(pins.map(p=>p.git_blob));
 if(pins.length!==14||pinnedIDs.size!==14||authorities.some(p=>pinnedIDs.has(p.git_blob)))throw Error("Immutable request accounting differs");
 const immutable={source_catalog:1,provider_catalog:1,copy_authorities:authorities.length,accepted_mod11_original_texts:pins.length,history_embedded_texts_no_GET:5,standard_catalog:1,nonproject_probe_sources:2,copied_sources:copy.length,copied_payloads:copy.length};
 immutable.total=immutable.source_catalog+immutable.provider_catalog+immutable.copy_authorities+immutable.accepted_mod11_original_texts+immutable.standard_catalog+immutable.nonproject_probe_sources+immutable.copied_sources+immutable.copied_payloads;
 const actual={run:1,activation_commit:1,preflight_live_owner:1,actual_jobs:1,total:4};
 const wait={normal_owner:1,normal_contents:n,normal_creation_commits:n,normal_total:1+2*n,maximum_owner:20,maximum_contents:20*n,maximum_creation_commits:n,maximum_total:20+21*n};
 const normal=k=>immutable.total+actual.total+wait.normal_total+3*k+(3+2*k);
 const conservative=k=>immutable.total+actual.total+wait.maximum_total+3*k+3*(3+2*k);
 const outcome_masks=[];
 for(let mask=0;mask<2**n;mask++){
  const pass=[],entered=[];for(let i=0;i<n;i++){entered[i]=edges.filter(e=>e.consumer_index===i+1).every(e=>pass[e.provider_index-1]);pass[i]=entered[i]&&!!(mask&(1<<i));}
  const count=entered.filter(Boolean).length;outcome_masks.push({mask,selected_outcome_bits:Array.from({length:n},(_,i)=>!!(mask&(1<<i))),entered,effective_status:entered.map((v,i)=>v?(pass[i]?"FULL_PASS":"REJECTED"):"UNENTERED_BLOCKED"),project_processes_maximum:3*count,controller_artifacts:3+2*count,normal_GETs:normal(count),conservative_GETs:conservative(count)});
 }
 const stage_patterns=[],meaning=["compile_rejected","checker_rejected","audit_rejected","full_PASS"];
 for(let pattern=0;pattern<4**n;pattern++){
  const stages=Array.from({length:n},(_,i)=>Math.floor(pattern/4**i)%4),entered=[],pass=[];let processes=0;
  for(let i=0;i<n;i++){entered[i]=edges.filter(e=>e.consumer_index===i+1).every(e=>pass[e.provider_index-1]);pass[i]=entered[i]&&stages[i]===3;if(entered[i])processes+=Math.min(stages[i]+1,3);}
  const count=entered.filter(Boolean).length;stage_patterns.push({pattern,stages,entered,effective_status:entered.map((v,i)=>v?["COMPILE_REJECTED","CHECKER_REJECTED","AUDIT_REJECTED","FULL_PASS"][stages[i]]:"UNENTERED_BLOCKED"),project_processes:processes,controller_artifacts:3+2*count,normal_GETs:normal(count),conservative_GETs:conservative(count)});
 }
 const cutoff_prefixes=Array.from({length:n+1},(_,k)=>({entered:k,unentered:n-k,project_processes_maximum:3*k,controller_artifacts_maximum:3+2*k,normal_GETs:normal(k),conservative_GETs:conservative(k)}));
 const compressed=copy.filter(p=>p.transport.kind==="BOUNDED_ZLIB_GIT"),raw=copy.filter(p=>p.transport.kind==="RAW_GIT");
 const payloadBytes=p=>p.transport.kind==="BOUNDED_ZLIB_GIT"?p.transport.payload.bytes:p.object.bytes;
 return{schema:"ORIGINAL196_CAUSAL_FOUR_CURRENT12_FINITE_BUDGET_V1",controller,source_count:n,selected_edges:edges,copy_count:copy.length,archive_donors:0,
 limits:{per_process_seconds:1200,address_space_bytes:8589934592,threads:1,cohort_budget_seconds:19800,job_timeout_seconds:21600,artifact_controller_cap:15,artifact_total_cap:16,request_cap:750,entry_request_reserve:150,binding_wait_seconds:600,binding_max_polls:20,response_bytes:8388608},
 immutable_GETs:immutable,actual_run_metadata_GETs:actual,binding_wait_GETs:wait,entered_target_GETs:{per_target_live_owner:1,per_target_binding_contents:1,per_target_creation_commit:1,maximum_total:3*n},
 artifacts:{probe:1,context:1,compile_per_target:1,result_per_target:1,final:1,controller_maximum:3+2*n,fallback:1,total_maximum:4+2*n,normal_metadata_GETs:3+2*n,maximum_metadata_GETs:3*(3+2*n),upload_retries:0},
 normal_all_PASS_GETs:normal(n),conservative_all_entered_GETs:conservative(n),maximum_project_processes:3*n,probe_processes:2,private_probe_no_project_credit:true,maximum_target_reserve_seconds:5260,final_preservation_reserve_seconds:1010,entry_cutoff_seconds_after_actual_job_start:13530,
 transport_payloads:{foundation_compressed_bytes:compressed[0].transport.payload.bytes,foundation_expected_raw_bytes:compressed[0].object.bytes,foundation_decoding_limit:13922985,largest_RAW_GIT_bytes:Math.max(...raw.map(p=>p.object.bytes)),conservative_largest_base64_JSON_response_bytes:6374064,maximum_JSON_response_bytes:8388608,total_source_bytes:copy.reduce((s,p)=>s+p.source.bytes,0),total_payload_bytes:copy.reduce((s,p)=>s+payloadBytes(p),0),total_exact_decoded_object_bytes:copy.reduce((s,p)=>s+p.object.bytes,0)},
 outcome_masks,stage_meaning:meaning,stage_patterns,cutoff_prefixes,
 qualification:"Four fresh targets form the exact chain 2<-1,3<-2,4<-3. A consumer requires the same-run parent FULL PASS and exact object before local intent and every process. Fourteen saved original mod11 evidence texts add immutable GETs; five history texts are embedded and add none. All limits, denial handling, artifact immutability and source-entry gates remain unchanged. This finite upper bound grants no exception to runtime cutoffs or observed denial."};
}
