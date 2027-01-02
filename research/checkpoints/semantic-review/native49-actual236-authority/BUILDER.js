function native49AuthorityModel(d,H) {
 const eq=H.equal,J=v=>"json.loads("+JSON.stringify(JSON.stringify(v))+")";
 const checks=[],out=[],objects={},names={};
 const line=s=>out.push("    "+s),ck=(name,ok)=>checks.push({name,ok:ok===true});
 const test=(py,ok,label)=>{ck(label,ok);line("require("+py+", "+JSON.stringify(label)+")");};
 const E=value=>({py:J(value),value});
 const A=(role,...keys)=>{let value=objects[role],py=names[role];for(const k of keys){if(value==null||!(k in Object(value)))throw Error("Missing selector "+role+"."+keys.join("."));value=value[k];py+="["+JSON.stringify(k)+"]";}return{py,value};};
 const P=role=>({py:'m["baseline"]['+JSON.stringify(d.document_baseline_roles[role])+']',value:d.documents[role].pin});
 const same=(xs,label)=>test(xs.map(x=>x.py).join(" == "),xs.every(x=>eq(x.value,xs[0].value)),label);
 const expect=(x,v,label)=>same([x,E(v)],label);
 const flags=(role,fields)=>{for(const[k,v]of Object.entries(fields))expect(A(role,k),v,role+"."+k);};
 const links=(role,fields)=>{for(const[k,r]of Object.entries(fields))same([A(role,k),P(r)],role+" exact pin "+k);};
 const sorted=xs=>[...xs].sort(),sum=(xs,f)=>xs.reduce((n,x)=>n+f(x),0);
 ck("input.schema",d.schema==="P196_NATIVE49_ACTUAL236_AUTHORITY_COMPONENT_INPUT_V1");
 ck("input.selection_independent",d.selection==="CALLER_OWNS_EXACT_SELECTION_COUNTS_AND_FRESHNESS");
 ck("input.role_sets",eq(sorted(Object.keys(d.documents)),sorted(Object.keys(d.document_baseline_roles))));
 for(const[role,w]of Object.entries(d.documents)){
  ck("whole_input."+role,eq(H.textPin(w.raw),w.pin));
  ck("baseline_input."+role,eq(d.baseline[d.document_baseline_roles[role]],w.pin));
  objects[role]=JSON.parse(w.raw);names[role]=role==="providers236"?"providers49":"n49_"+role;
 }
 line("# Actual236/current1194: literal233 prefix plus three original Native48 source/full-type admissions.");
 line("# Separate successful recovery is ratified; original spent adopter remains UNKNOWN.");
 line("# Caller preloads prior_manifest48 and owns current selection/count/freshness gates.");
 line("authority_pins49 = "+J(d.baseline));
 line('require(all(m["baseline"].get(k) == v for k,v in authority_pins49.items()), "Exact actual236 authority baseline pins")');
 for(const[role,key]of Object.entries(d.document_baseline_roles)){
  const n=names[role];line(n+'_raw = get_blob(m["baseline"]['+JSON.stringify(key)+'])');
  test('identity('+n+'_raw) == m["baseline"]['+JSON.stringify(key)+']',eq(H.textPin(d.documents[role].raw),d.documents[role].pin),"Complete authority bytes "+role);
  line(n+" = json.loads("+n+"_raw)");
 }
 const a=objects.adoption48,p=objects.providers236,c=objects.current1194,m48=objects.frozen_manifest48,o=objects.observation;
 const pp=objects.prior_providers233,pc=objects.prior_current1189,pa=objects.prior_adoption47,rb=objects.member_readback,inv=objects.inventory;
 const rr=objects.recovery_result,rc=objects.recovery_receipt,ra=objects.ratification48,ri=objects.recovery_input_map;
 const origin={run_id:53345309804,job_id:165207094301,head:"0074f5fa6485cb5e10949d4ebc99cf8e037af089",stage:"d386479c96e74ec4228e907df6e0c8830f734f14",attempt:1,run_number:1};
 const counts={original_runtime_providers:233,prior_providers:233,admitted:3,providers:236,entered:5,rejected:2,source_rejected:2,held_source_objects:0,held_source_object_bytes:0,uninvoked:4,unresolved:0,no_source_entry:0,exclusions:1194,new_public_types:7,new_ordered_audits:7,total_object_bytes:135957416,held_source_consumption_delta:0};
 same([{py:"prior_manifest48",value:m48},A("frozen_manifest48")],"Caller preloads exact original Native48 manifest");
 flags("frozen_manifest48",{schema:"P196_FINITE196_NATIVE48_MANIFEST_V1",counts:{copied_providers:233,copied_object_bytes:134077296,new_sources:9,source_bytes:51733,drivers:9,driver_bytes:11131,public_types:18,ordered_audits:16}});
 for(const[r,k]of [["prior_providers233","actual233"],["prior_current1189","current1189"],["prior_adoption47","native47_adoption"],["prior_ratification47","native47_ratification"]])same([A("frozen_manifest48","baseline",k),P(r)],"Original233 authority "+k);
 same([{py:'m["runtime"]',value:m48.runtime},A("frozen_manifest48","runtime")],"Official native311 runtime retained");
 flags("adoption48",{schema:"P196_FINITE196_NATIVE48_ROOT_RECONCILIATION_V1",status:"INDEPENDENT_NATIVE48_EVIDENCE_RECONCILED_PENDING_ROOT_RATIFICATION",origin,comparisons:2875,findings:[],complete_batch:true,complete_partition:true,counts,original_provider_count:233,admission_base_provider_count:233,provider_count_after_admission:236,first233_complete_rows_literal:true,new_original_object_bytes:1880120,provider_recompilations:0,original_failed_held_driver_credit:0,held_source_consumption_delta:0,held_source_recompilation_authorized:false,original_adopter_entry_outcome:"UNKNOWN",original_adopter_result:null,original_adopter_replay_authorized:false});
 links("adoption48",{prior_actual233:"prior_providers233",prior_current1189:"prior_current1189",prior_native47_adoption:"prior_adoption47",prior_native47_ratification:"prior_ratification47",inventory:"inventory",custody:"custody",observer_result:"observation",observer_peer:"observer_peer",actual_observer_entry:"observer_entry",actual_observer_receipt:"observer_receipt",observer_postcheck:"observer_postcheck",whole_member_readback:"member_readback",binary_full_readback:"member_readback",physical_readback:"physical_readback",companion_physical_readback:"companion_readback",original_raw_tree_record:"raw_tree_record",frozen_manifest_identity:"frozen_manifest48",current_native48_manifest_identity:"frozen_manifest48"});
 same([A("adoption48","prior_native47_ratification_record"),A("prior_ratification47")],"Complete prior47 ratification retained");
 expect(A("adoption48","original_execution_authority"),{providers:d.documents.prior_providers233.pin,current:d.documents.prior_current1189.pin,adoption:d.documents.prior_adoption47.pin,ratification:d.documents.prior_ratification47.pin,provider_count:233,total_object_bytes:134077296,manifest:d.documents.frozen_manifest48.pin},"Original execution remains actual233");
 const historyKeys=ri.history_keys;
 test('len(n49_recovery_input_map["history_keys"]) == 240',historyKeys.length===240,"Exact240 historical fields");
 for(const k of historyKeys)same([A("adoption48",k),A("prior_adoption47",k)],"Complete retained historical field "+k);
 expect(A("adoption48","observer_execution"),{actual_observer_invocations:1,complete_results:1,valid_results:1,original_job_log_requests:1},"Exactly one original observer and log");
 for(const k of ["actual_observer_invocations","complete_results","valid_results","original_job_log_requests"])expect(A("adoption48",k),1,"Observation count "+k);

 flags("recovery_entry",{schema:"P196_ROOT_NATIVE48_SPENT_UNKNOWN_RECOVERY_ENTRY_V1",status:"ROOT_AUTHORIZED_SINGLE_BOUNDED_RECOVERY",entry:"reconcileNative48SpentUnknownAdopter(I,H,X)",authorized:true,automatic_retry_allowed:false,original_or_retained_validator_builder_calls_authorized:0,original_endpoint_calls_authorized:0,source_type_or_native_calls_authorized:0,original_adopter_outcome:"UNKNOWN"});
 links("recovery_entry",{prior_providers:"prior_providers233",prior_current:"prior_current1189",prior_adoption:"prior_adoption47",prior_ratification:"prior_ratification47",unknown_entry:"unknown_entry",unknown_record:"unknown_record",peer:"recovery_peer",input_map:"recovery_input_map"});
 flags("recovery_result",{schema:"P196_NATIVE48_SPENT_UNKNOWN_RECONCILIATION_RESULT_V1",status:"INDEPENDENT_DATA_ONLY_RECORDS_FOR_ROOT_RATIFICATION",counts,complete_batch:true,original_adopter_outcome:"UNKNOWN",original_adopter_result:null,original_entry_spent:true,original_entry_replay_authorized:false});
 links("recovery_result",{recovery_entry:"recovery_entry",recovery_peer:"recovery_peer"});
 same([A("recovery_result","recovery_source"),A("recovery_entry","source"),A("recovery_receipt","source"),A("adoption48","reconciliation","source")],"Exact separate recovery source");
 same([A("recovery_entry","evidence_checker"),A("adoption48","reconciliation","evidence_checker")],"Exact evidence checker identity");
 for(const[k,role]of [["adoption","adoption48"],["current","current1194"],["providers","providers236"]]){
  same([A("recovery_result","documents",k,"pin"),P(role),A("recovery_receipt","documents",k)],"Returned "+k+" identity");
  test('identity(n49_recovery_result["documents"]['+JSON.stringify(k)+']["raw"].encode("utf-8")) == '+P(role).py,eq(H.textPin(rr.documents[k].raw),d.documents[role].pin),"Returned full "+k+" bytes");
  test('json.loads(n49_recovery_result["documents"]['+JSON.stringify(k)+']["raw"]) == '+names[role],eq(JSON.parse(rr.documents[k].raw),objects[role]),"Returned complete "+k+" value");
 }
 flags("recovery_receipt",{schema:"P196_ROOT_NATIVE48_SEPARATE_RECOVERY_RECEIPT_V1",status:"ACTUAL_SEPARATE_RECONCILIATION_CLOSED",actual_invocations:1,complete_results:1,evidence_comparisons:2875,construction_comparisons:334,root_comparisons:35,findings:[],counts,original_adopter_outcome:"UNKNOWN",original_adopter_result:null,original_adopter_entry_spent:true,original_adopter_replay_authorized:false});
 links("recovery_receipt",{entry:"recovery_entry",result:"recovery_result",full_peer:"recovery_peer",input_map:"recovery_input_map",root_postcheck:"recovery_postcheck",original_adopter_entry:"unknown_entry",original_adopter_incident:"unknown_record"});
 for(const[k,n]of [["evidence_validation",2875],["output_construction",334]]){
  expect(A("recovery_result",k,"comparisons"),n,"Closed recovery "+k+" count");
  expect(A("recovery_result",k,"findings"),[],"Closed recovery "+k+" findings");
  test('all(x["pass"] for x in n49_recovery_result['+JSON.stringify(k)+']["checks"])',rr[k].checks.every(x=>x.pass===true),"Closed recovery "+k+" success");
 }
 same([A("recovery_result","evidence_validation","input_map"),P("recovery_input_map")],"Actual evidence input map");
 expect(A("recovery_result","evidence_validation","original_adopter_outcome"),"UNKNOWN","Evidence retains UNKNOWN");
 expect(A("recovery_result","evidence_validation","actual_native_origin"),origin,"Evidence native origin");
 same([A("recovery_result","execution"),A("recovery_receipt","execution")],"Separate recovery execution literal");
 for(const[k,v]of Object.entries(rr.execution))expect(A("recovery_result","execution",k),0,"Recovery prohibited action count "+k);
 flags("recovery_postcheck",{comparisons:35,findings:[],original_adopter_outcome:"UNKNOWN",original_adopter_replay_authorized:false});
 links("recovery_postcheck",{result:"recovery_result",entry:"recovery_entry",peer:"recovery_peer"});
 test('all(x["pass"] for x in n49_recovery_postcheck["checks"])',objects.recovery_postcheck.checks.every(x=>x.pass===true),"Root recovery postcheck complete success");
 expect(A("recovery_peer","findings"),[],"Distinct recovery peer clear");
 for(const k of ["source","input_map","evidence_checker"])same([A("recovery_peer",k),A("recovery_entry",k)],"Recovery peer "+k);
 for(const[k,r]of [["entry","recovery_entry"],["peer","recovery_peer"],["input_map","recovery_input_map"]])same([A("adoption48","reconciliation",k),P(r)],"Adoption recovery "+k);
 for(const[k,r]of [["providers","prior_providers233"],["current","prior_current1189"],["adoption","prior_adoption47"],["ratification","prior_ratification47"]])same([A("adoption48","reconciliation","prior_authority",k),A("recovery_input_map","prior_authority",k),P(r)],"Recovery prior authority "+k);
 for(const k of ["original_or_retained_validator_builder_calls","original_observer_calls","original_native_source_type_calls","original_endpoint_calls"])expect(A("adoption48","reconciliation",k),0,"No recovery replay "+k);
 for(const k of ["historical_verifier_reexecution","original_current_builder_result_reconstructed","binary_bytes_reread_by_reconciliation","automatic_retry_allowed"])expect(A("adoption48","reconciliation",k),false,"Recovery scope "+k);
 flags("unknown_record",{status:"ACTUAL_ENTRY_OUTCOME_UNKNOWN_NO_AUTOMATIC_RETRY",result_pin_returned:false,result_status:"UNKNOWN",source_entry_consumed:true,authority_update_published:false,automatic_retry:false});
 same([A("unknown_record","actual_entry"),P("unknown_entry")],"Spent original entry exact");
 same([A("adoption48","reconciliation","original_spent_unknown","record"),P("unknown_record")],"Unknown record pin");
 same([A("adoption48","reconciliation","original_spent_unknown","record_value"),A("unknown_record")],"Whole unknown record literal");
 same([A("adoption48","reconciliation","original_spent_unknown","entry"),P("unknown_entry")],"Unknown entry retained");
 same([A("adoption48","reconciliation","original_spent_unknown","entry_record"),A("unknown_entry")],"Whole original entry literal");
 for(const[k,v]of Object.entries({outcome:"UNKNOWN",result:null,result_pin_returned:false,entry_spent:true,automatic_retry_allowed:false,original_builder_pass_claimed:false,data_function_entry_added_to_lean_consumption:false}))expect(A("adoption48","reconciliation","original_spent_unknown",k),v,"Original unknown boundary "+k);
 test(P("unknown_entry").py+' != '+P("recovery_entry").py,!eq(d.documents.unknown_entry.pin,d.documents.recovery_entry.pin),"New recovery differs from spent original");

 flags("observation",{status:"VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES",comparisons:888,findings:[],run_id:origin.run_id,job_id:origin.job_id,head:origin.head,complete_batch:true,restored_providers:233,selected_sources:9,admitted_source_count:3,admitted_full_types:7,admitted_ordered_audits:7,all_current_members_read:true,current_member_count:68,actual_native_or_provider_execution_by_observer:0,old_original_endpoint_requests:0});
 flags("observer_receipt",{findings:[],comparisons:888,actual_observer_invocations:1,source_compiler_invocations:0,original_endpoint_requests:0,authority_changes:0});
 links("observer_receipt",{entry:"observer_entry",result:"observation",peer:"observer_peer",root_postcheck:"observer_postcheck"});
 for(const k of ["source","plan","input","peer"])same([A("observer_receipt",k),A("observer_entry",k)],"Observer receipt/entry "+k);
 same([A("observer_entry","source"),A("adoption48","observer")],"Observer source not result");
 same([A("observer_entry","plan"),A("adoption48","observer_plan"),A("observation","plan")],"Observer exact plan");
 same([A("observer_entry","input"),A("adoption48","observer_input")],"Observer exact input");
 links("observer_entry",{custody:"custody",whole_member_readback:"member_readback"});
 expect(A("observer_peer","findings"),[],"Observer peer clear");
 for(const k of ["source","plan","input"])same([A("observer_peer",k),A("observer_entry",k)],"Observer peer "+k);
 expect(A("observer_postcheck","findings"),[],"Observer Root postcheck clear");
 same([A("observation","source_dispositions"),A("adoption48","source_dispositions")],"Complete original nine dispositions");
 const docroles={run:"original_run",jobs:"original_jobs",result:"original_result",inventory:"inventory",activation:"activation",custody:"custody"};
 expect({py:'sorted(n49_observation["documents"])',value:sorted(Object.keys(o.documents))},sorted(Object.keys(docroles)),"Observer exact six document keys");
 for(const[k,r]of Object.entries(docroles))same([A("observation","documents",k),P(r)],"Observer original "+k);
 flags("custody",{origin,activation_values_equal:true,original_log_requests:1,current_members:68,current_bytes:2811991,prior_provider_compiler_invocations:0,source_compiler_invocations:5,imported_type_compiler_invocations:3,admissions_claimed:0,findings:[]});
 links("custody",{run:"original_run",jobs:"original_jobs",result:"original_result",inventory:"inventory",activation_published:"activation",activation_saved:"activation_saved",member_readback:"member_readback",physical_readback:"physical_readback"});
 same([A("activation"),A("activation_saved")],"Published/saved activation values equal");
 same([A("custody","current_authority"),A("ratification48","prior_authority")],"Original233 authority preserved");
 same([A("custody","origin"),A("observer_entry","origin"),A("adoption48","origin")],"Complete native origin consistent");
 for(const k of ["run_id","job_id","head"])same([A("observer_receipt","origin",k),A("custody","origin",k)],"Compact observer origin "+k);
 flags("original_result",{status:"NATIVE_FAILURE_WITH_PRESERVED_EVIDENCE",run_id:origin.run_id,head:origin.head,attempt:1,run_number:1,native_exit_code:1,members:68,git_ref_changes:0,old_original_endpoint_requests:0});
 links("original_result",{manifest:"frozen_manifest48",inventory:"inventory"});
 same([A("original_result","controller"),A("activation","controller"),A("publication_entry","controller")],"Exact original48 controller");
 flags("original_run",{id:origin.run_id,head_sha:origin.head,status:"completed",conclusion:"failure"});
 expect(A("original_jobs","total_count"),1,"Single original job");
 for(const[k,v]of Object.entries({id:origin.job_id,status:"completed",conclusion:"failure"}))expect(A("original_jobs","jobs",0,k),v,"Original job "+k);
 flags("inventory",{run_id:origin.run_id,head:origin.head,native_exit_code:1,file_count:68,unique_blob_count:61,total_bytes:2811991});
 flags("member_readback",{status:"ALL_ORIGINAL_MEMBER_BYTES_VERIFIED",origin,file_count:68,unique_blob_count:61,total_bytes:2811991,binary_members:6,findings:[],original_endpoint_requests:0,source_invocations:0,type_invocations:0});
 links("member_readback",{inventory:"inventory",physical_readback:"physical_readback",raw_tree_record:"raw_tree_record"});
 same([A("inventory","raw_tree"),A("adoption48","original_raw_tree"),A("custody","raw_tree"),A("raw_tree_record","sha")],"Original raw tree exact");
 expect(A("raw_tree_record","truncated"),false,"Complete raw tree");
 test('[{"path":x["path"],"pin":x["pin"]} for x in n49_member_readback["checks"]] == n49_inventory["files"]',eq(rb.checks.map(x=>({path:x.path,pin:x.pin})),inv.files),"Whole68 readback matches inventory");
 test('all(x["byte_verified"] for x in n49_member_readback["checks"])',rb.checks.every(x=>x.byte_verified===true),"All68 members whole-byte verified");
 test('len([x for x in n49_member_readback["checks"] if x["encoding"] == "base64"]) == 6',rb.checks.filter(x=>x.encoding==="base64").length===6,"Six binary members");
 for(const role of ["physical_readback","companion_readback","stage_readback"])expect(A(role,"mismatches"),0,"Physical readback "+role+" clear");
 same([A("custody","physical_checkpoint","commit"),A("physical_readback","commit"),A("member_readback","physical_checkpoint")],"Original physical checkpoint");
 same([A("adoption48","physical_checkpoint"),A("custody","physical_checkpoint")],"Whole physical checkpoint literal");
 same([A("adoption48","companion_physical_checkpoint","commit"),A("companion_readback","commit")],"Observer companion checkpoint");
 const pub=a.current_native48_publication_history;
 for(const[k,r]of [["entry","publication_entry"],["result","publication_result"],["stage_readback","stage_readback"],["activation","activation"]])same([A("adoption48","current_native48_publication_history",k),P(r)],"Publication "+k);
 expect(A("adoption48","current_native48_publication_history","separate_publisher_receipt"),null,"No separate publisher receipt invented");
 for(const[k,v]of Object.entries({status:"ACTUAL_SINGLE_PUBLICATION_COMPLETE",publisher_invocations:1,native_activations:1,automatic_retry:false,stage:origin.stage,head:origin.head}))expect(A("adoption48","current_native48_publication_history",k),v,"Publication "+k);
 same([A("publication_result","commit"),A("adoption48","origin","head")],"Publication is native head");
 same([A("publication_result","parent"),A("activation","stage_commit"),A("adoption48","origin","stage")],"Publication actual stage separate from prepared record");
 same([A("publication_result","activation"),P("activation")],"Publication activation pin");
 for(const k of ["controller","manifest","workflow","peer","release"])same([A("publication_entry",k),A("activation",k)],"Publication exact "+k);
 links("publication_entry",{manifest:"frozen_manifest48",actual_data_receipt:"validation_receipt",prepared_readback:"stage_readback"});
 flags("activation",{source_count:9,full_public_type_count:18,ordered_audit_count:16,automatic_retry_allowed:false,prior_provider_compiler_invocations_authorized:0});
 same([A("adoption48","current_native48_transport_history","retained_closed_native42"),A("prior_adoption47","current_native47_transport_history","retained_closed_native42")],"Closed42 transport literal");
 same([A("adoption48","current_native48_transport_history","current_controller"),A("activation","controller")],"Current transport controller");
 same([A("adoption48","current_native48_activation_consumer_reuse","controller"),A("activation","controller")],"Activation consumer controller");
 same([A("adoption48","current_native48_activation_consumer_reuse","actual_publisher_entry"),P("publication_entry")],"Activation consumer entry");
 same([A("adoption48","current_native48_activation_consumer_reuse","actual_publisher_result"),P("publication_result")],"Activation consumer result");
 same([A("adoption48","prior_native47_activation_consumer_reuse"),A("prior_adoption47","current_native47_activation_consumer_reuse")],"Prior activation consumer literal");

 flags("validation_receipt",{status:"ACTUAL_COMPLETE_PINNED_DATA_VALIDATION_PASS",documents:948,document_bytes:166153826,require_evaluations:11843,distinct_require_sites:4199,unvisited_require_sites:0,findings:[]});
 links("validation_receipt",{manifest:"frozen_manifest48",result:"validation_result"});
 same([A("validation_receipt","controller"),A("activation","controller")],"Full-data gate original controller");
 same([A("adoption48","complete_validation_preflight","result"),P("validation_result")],"Original48 data result");
 same([A("adoption48","complete_validation_preflight","receipt"),P("validation_receipt")],"Original48 data receipt");
 flags("validation_result",{status:"PASS_COMPLETE_PINNED_VALIDATION",documents_whole_read:948,document_bytes:166153826,findings:[]});
 expect(A("validation_result","cases",0,"actual_outcome"),"RETURNED","Full data gate returned");
 expect(A("validation_result","cases",0,"matches_expected"),true,"Full data gate matches");
 for(const k of ["require_failures","validate_inputs_unvisited_require_sites","failure_details"])expect(A("validation_result","cases",0,k),[],"Full data gate "+k);
 same([A("validation_result","cases",0,"manifest"),P("frozen_manifest48")],"Full data case manifest");
 same([A("validation_result","cases",0,"controller"),A("activation","controller")],"Full data case controller");
 same([A("validation_result","cases",0,"inputs_verified","counts"),A("frozen_manifest48","counts")],"Original selection counts frozen48");
 same([A("validation_result","cases",0,"inputs_verified","baseline"),A("frozen_manifest48","baseline")],"Original data baseline frozen48");
 expect(A("validation_result","exact_prior_validation_index_guard","findings"),[],"Retained AST guard clear");
 expect(A("validation_result","exact_prior_validation_index_guard","global_index_allowance"),false,"No global index allowance");
 flags("providers236",{schema:"P196_ACTUAL236_QUALIFIED_PROVIDER_TABLE_V1",status:"INDEPENDENT_NATIVE48_QUALIFIED_OBJECT_UNION_PENDING_ROOT_RATIFICATION",counts:{prior_qualified:233,original_runtime_qualified:233,new_source_and_type_admissions:3,providers:236,total_object_bytes:135957416,new_object_bytes:1880120,new_public_types:7,new_ordered_audits:7,held_source_consumption_delta:0,held_source_recompilations:0}});
 links("providers236",{retained_actual233:"prior_providers233",retained_native47_adoption:"prior_adoption47",adoption:"adoption48",reconciliation:"adoption48",current1194:"current1194",recovery_entry:"recovery_entry",spent_unknown_adopter_entry:"unknown_entry"});
 test('providers49["providers"][:233] == n49_prior_providers233["providers"]',eq(p.providers.slice(0,233),pp.providers),"First233 complete rows literal");
 test('providers49["providers"][233:] == n49_adoption48["source_and_type_admissions"]',eq(p.providers.slice(233),a.source_and_type_admissions),"Only three original48 admissions appended");
 test('len(providers49["providers"]) == 236',p.providers.length===236,"Actual236 count");
 test('sum(x["object"]["bytes"] for x in providers49["providers"]) == 135957416',sum(p.providers,x=>x.object.bytes)===135957416,"Actual236 object-byte sum");
 same([A("providers236","binary_full_readback","prior233"),A("prior_providers233","binary_full_readback")],"Prior binary evidence literal");
 same([A("providers236","binary_full_readback","native48"),P("member_readback")],"Current48 binary evidence");
 expect({py:'[x["index"] for x in n49_adoption48["source_and_type_admissions"]]',value:a.source_and_type_admissions.map(x=>x.index)},[0,3,4],"Only original pass indexes0/3/4");
 for(let z=0;z<3;z++){
  const row=a.source_and_type_admissions[z],idx=row.index;
  for(const k of ["module","source","driver"])same([A("adoption48","source_and_type_admissions",z,k),(k==="driver"?A("frozen_manifest48","build_order",idx,"public_type_audit","source"):A("frozen_manifest48","build_order",idx,k)),A("observation","admitted_candidates",z,k)],"Admission"+idx+" exact "+k);
  for(const k of ["source_API","source_peer"])same([A("adoption48","source_and_type_admissions",z,k),A("adoption48","selected_source_evidence",idx,k)],"Admission"+idx+" retained "+k);
  for(const[k,kk]of [["source_API","api"],["source_peer","peer"]])same([A("adoption48","source_and_type_admissions",z,k),A("frozen_manifest48","build_order",idx,kk)],"Admission"+idx+" frozen "+kk);
  same([A("adoption48","source_and_type_admissions",z,"public_types"),A("observation","admitted_candidates",z,"public_type_count")],"Admission"+idx+" public types");
  same([A("adoption48","source_and_type_admissions",z,"ordered_source_audits"),A("adoption48","source_and_type_admissions",z,"ordered_type_audits"),A("observation","admitted_candidates",z,"ordered_audits")],"Admission"+idx+" ordered audits");
  same([A("adoption48","source_and_type_admissions",z,"printed_axioms"),A("observation","admitted_candidates",z,"printed_axioms")],"Admission"+idx+" printed axioms");
  expect(A("adoption48","source_and_type_admissions",z,"original_run"),origin,"Admission"+idx+" actual origin");
  for(const k of ["object","object_member","type_object_member"])same([A("adoption48","source_and_type_admissions",z,k),A("observation","admitted_candidates",z,k)],"Admission"+idx+" exact "+k);
  for(const k of ["source_receipt","qualified_receipt","type_receipt"])same([A("adoption48","source_and_type_admissions",z,"evidence",k),A("observation","admitted_candidates",z,k)],"Admission"+idx+" actual "+k);
  for(const field of ["object_member","type_object_member"]){
   const bm=row[field],j=rb.checks.findIndex(x=>x.path===bm.path);if(j<0)throw Error("Missing binary "+bm.path);
   same([A("adoption48","source_and_type_admissions",z,field,"pin"),A("member_readback","checks",j,"pin")],"Admission"+idx+" full binary "+field);
   expect(A("member_readback","checks",j,"encoding"),"base64","Admission"+idx+" binary encoding "+field);
  }
 }
 flags("current1194",{schema:"P196_CURRENT_ORIGINAL1194_CONSUMPTION_V1",status:"INDEPENDENT_NATIVE48_SOURCE_CONSUMPTION_UNION_PENDING_ROOT_RATIFICATION",prior_count:1189,held_source_consumption_delta:0,entered_native48_count:5,count:1194,data_function_entry_added_to_source_ledger:false,source_or_provider_or_audit_execution_by_reconciliation:0,historical_registry_or_ledger_writes:0,original_endpoint_requests:0,native48_unresolved:[],native48_no_source_entry:[]});
 links("current1194",{prior_context:"prior_current1189",native48_adoption:"adoption48",native48_reconciliation:"adoption48",native48_observation:"observation",native48_inventory:"inventory",recovery_entry:"recovery_entry",spent_unknown_adopter_entry:"unknown_entry"});
 const union=sorted([...new Set([...pc.excluded_source_ids,...a.consumed.map(x=>x.source.git_blob)])]);
 test('n49_current1194["excluded_source_ids"] == sorted(set(n49_prior_current1189["excluded_source_ids"] + [x["source"]["git_blob"] for x in n49_adoption48["consumed"]]))',eq(c.excluded_source_ids,union),"Source-only1194 union");
 test('len(set(n49_current1194["excluded_source_ids"])) == 1194',new Set(c.excluded_source_ids).size===1194,"Unique1194 exclusions");
 same([A("current1194","entered_native48"),A("adoption48","consumed")],"Exact five consumptions");
 same([A("current1194","native48_uninvoked"),A("adoption48","uninvoked")],"Exact four uninvoked sources");
 for(const[field,expected]of [["consumed",[0,1,3,4,6]],["rejected_sources",[1,6]],["uninvoked",[2,5,7,8]]])expect({py:'[x["index"] for x in n49_adoption48['+JSON.stringify(field)+']]',value:a[field].map(x=>x.index)},expected,"Partition "+field);
 for(let j=0;j<a.source_dispositions.length;j++){
  same([A("adoption48","source_dispositions",j,"source"),A("frozen_manifest48","build_order",j,"source")],"Disposition"+j+" frozen source");
  same([A("adoption48","selected_source_evidence",j,"source"),A("frozen_manifest48","build_order",j,"source")],"Evidence"+j+" frozen source");
 }
 for(let j=0;j<a.original_uninvoked_records.length;j++){
  const u=a.original_uninvoked_records[j],idx=u.record.index,f=inv.files.findIndex(x=>x.path==="source_"+idx+"/UNINVOKED.json");
  same([A("adoption48","original_uninvoked_records",j,"pin"),A("inventory","files",f,"pin")],"Uninvoked"+idx+" whole member");
  expect(A("adoption48","original_uninvoked_records",j,"record","compiler_invocations"),0,"Uninvoked"+idx+" zero entry");
  same([A("adoption48","original_uninvoked_records",j,"record","source"),A("frozen_manifest48","build_order",idx,"source")],"Uninvoked"+idx+" source");
 }

 flags("ratification48",{schema:"P196_ROOT_ACTUAL236_AUTHORITY_RATIFICATION_V1",status:"ROOT_RATIFIED_NATIVE48_THREE_SOURCE_AND_TYPE_ADMISSIONS_BY_SEPARATE_RECONCILIATION",original_run:origin.run_id,original_job:origin.job_id,original_head:origin.head,counts,first233_complete_rows_literal:true,all240_historical_fields_literal:true,recompilation_of_admitted_sources_authorized:false,original_adopter_outcome:"UNKNOWN",original_adopter_result:null,original_adopter_replay_authorized:false,global_status:{original196:"OPEN",unrestricted_all_N_DFA:"OPEN"}});
 links("ratification48",{providers:"providers236",current:"current1194",adoption:"adoption48",actual_reconciliation_receipt:"recovery_receipt",actual_reconciliation_result:"recovery_result",actual_reconciliation_entry:"recovery_entry",root_postcheck:"recovery_postcheck",actual_observer_receipt:"observer_receipt",actual_observer_result:"observation",whole_member_readback:"member_readback",original_custody:"custody",original_adopter_entry:"unknown_entry",original_adopter_incident:"unknown_record"});
 expect(A("adoption48","global_status"),{Decimal196Conjecture:"OPEN",unrestricted_original_no_finite_DFA:"OPEN",actual_certificate:"NONE"},"No original196 or unrestricted-DFA promotion");
 line('providers = providers49["providers"]');
 return{schema:"P196_NATIVE49_ACTUAL236_AUTHORITY_STATIC_MODEL_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),block:out.join("\n")+"\n",scope:"Pure whole-input JSON comparison and Python text rendering only. No old or current validator, recovery, observer, native, compiler, publisher, original endpoint or ref invocation. Root owns actual execution."};
}
function buildNative49AuthorityBlock(d,H){const r=native49AuthorityModel(d,H);if(r.findings.length)throw Error("Authority input findings: "+JSON.stringify(r.findings));return r.block;}
function validateNative49AuthorityComponent(d,H){const r=native49AuthorityModel(d,H);return{schema:r.schema,comparisons:r.comparisons,checks:r.checks,findings:r.findings,block_identity:H.textPin(r.block),scope:r.scope};}
