function buildFoundation177RelaxedActualSource(B,U){
 const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const pool={},stages=[];let source=B.donor.body;
 function retain(body){const r=id(body);pool[r.computed_git_blob]={record:r,body};return r;}
 const first=retain(source);
 function replaceAll(label,before,after,expected){
  if(!before.length||before===after)throw Error("Invalid construction change "+label);
  const starts=[];let p=0;while((p=source.indexOf(before,p))>=0){starts.push(p);p+=before.length;}
  if(!starts.length||(expected!==undefined&&starts.length!==expected))throw Error(label+" occurrences "+starts.length+" expected "+expected);
  const old=source,spans=starts.map((at,i)=>({before_offset:at,after_offset:at+i*(after.length-before.length),deleted:before,inserted:after,before_byte_offset:U.utf8Encode(old.slice(0,at)).length}));
  source=source.split(before).join(after);
  for(const s of spans)s.after_byte_offset=U.utf8Encode(source.slice(0,s.after_offset)).length;
  stages.push({label,before:retain(old),after:retain(source),spans});
 }
 function line(label,prefix,after){
  const lines=source.split("\n").filter(l=>l.trimStart().startsWith(prefix.trimStart()));if(lines.length!==1)throw Error(label+" source-line matches "+lines.length);
  replaceAll(label,lines[0],after,1);
 }
 const scope=B.scope.value,api=B.api.value,scopePin=B.scope.record,controllerPin=B.controller.record,inactivePin=B.inactive.record;
 if(scope.schema!=="p196-foundation177-relaxed-witness-strict-foundation-spec-v1"||scope.targets.length!==6||api.output.success_raw_count!==121)throw Error("Literal producer scope/API absent");
 replaceAll("actual function entry","verifyFoundationHighRay28Actual","verifyFoundation177AndRelaxedWitnessActual",1);
 replaceAll("component schema family","p196-foundation-high-ray28-","p196-foundation177-relaxed-witness-");
 replaceAll("component receipt member family","foundation-high-ray28-","foundation177-relaxed-");
 replaceAll("binding state","ROOT_BOUND_EXACT_FOUNDATION_COPY_FOR_HIGH_RAY28",api.binding.active_state,1);
 replaceAll("binding supplier mode","COPY_ONE_FOUNDATION_BUILD_HIGH_RAY28",api.binding.supplier_mode,1);
 replaceAll("success status","HIGH_RAY28_TWO_MODULES_TWO_FULL14_ENDPOINTS_ACCEPTED",api.output.acceptance_status);
 replaceAll("failure status","FAILED_NO_FULL_HIGH_RAY28_ACCEPTANCE",api.output.failure_status,1);
 replaceAll("component-only result status","MATCHED_FOUNDATION_HIGH_RAY28_COMPONENT_ORIGINALS_PENDING_ROOT_HOST_ADMISSION","MATCHED_FOUNDATION177_RELAXED_WITNESS_COMPONENT_ORIGINALS_PENDING_ROOT_HOST_ADMISSION",1);
 replaceAll("descriptive component name","high14 plus ray14","Foundation177 and relaxed witness");
 replaceAll("descriptive compact component name","HighRay28","Foundation177RelaxedWitness");
 replaceAll("scope exact byte identity",JSON.stringify(B.donor_scope_record),JSON.stringify(scopePin),1);
 replaceAll("inactive exact byte identity",JSON.stringify(B.donor_inactive_record),JSON.stringify(inactivePin),1);
 replaceAll("controller exact byte identity",JSON.stringify(B.donor_controller_record),JSON.stringify(controllerPin),1);
 line("six-module scope dimensions","  require(scope.schema===",'  require(scope.schema==="p196-foundation177-relaxed-witness-strict-foundation-spec-v1"&&targets.length===6&&scope.counts.fresh_modules===6&&scope.counts.new_full_endpoints===12&&scope.counts.explicit_arguments===177&&scope.counts.native_stages===18,"Exact six-module twelve-endpoint full177 plus zero-argument witness scope");');
 line("complete full caller arities","  same(targets.map(r=>r.full_statements.map",'  same(targets.map(r=>r.full_statements.map(s=>s.explicit_arguments)),[[10,21,12,11,15],[14],[7],[30,31],[26],[0,0]],"All twelve literal complete callers and177 explicit arguments");');
 line("literal target order","  same(targets.map(r=>r.module),",'  same(targets.map(r=>r.module),'+JSON.stringify(scope.targets.map(r=>r.module))+',"Exact original five Foundation177 targets then relaxed witness last");');
 line("endpoint cardinalities","  same(targets.map(r=>r.endpoints.length)",'  same(targets.map(r=>r.endpoints.length),[5,1,1,2,1,2],"Exact twelve endpoints across six selected modules");');
 line("strict native context dimensions","  require(scope.counts.retained_parent_objects",'  require(scope.counts.retained_parent_objects===1&&scope.counts.retained_parent_context_files===2&&scope.counts.initial_context_objects===1&&scope.counts.initial_context_files===14&&scope.counts.final_context_objects===7&&scope.counts.final_context_files===20,"Exact1/2 then1/14 then7/20 strict context");');
 line("original source selection provenance","  require(scope.source_control.handoff_record",'  require(scope.source_control.handoff_record.git_blob==="58ab5948bcbe633fc32710d114a205a30e45b6f9"&&scope.source_control.target_metadata_record.git_blob==='+JSON.stringify(scope.source_control.target_metadata_record.git_blob)+'&&scope.source_control.witness_packet_record.git_blob==="53eb77e87f663594e820219588dc57d2d392fc6a"&&scope.source_control.witness_metadata_record.git_blob==="c34b4becf1ed4ba07fb1a42ce141cd050a9eaa8a","Exact original177 packet and unchanged relaxed witness source metadata");\n  require(scope.source_control.empty_compile_query_means_not_queried===true&&scope.source_control.empty_compile_query_does_not_claim_axiom_free===true&&scope.source_control.ng7_imported_audit_and_same_object_replay_required===true&&scope.source_control.witness_last===true,"Truthful NG7 source observations and exact final witness scope");');
 line("copy and native inventory counts","  require(scope.foundation_copy_contract.required_fields.length",'  require(scope.foundation_copy_contract.required_fields.length===30&&scope.exporter_limits.raw_export_max_files===121&&scope.output_contract.success_raw_members===121,"Exact copy30 and native121 contracts");');
 line("compile observation subset","    same(row.source_axiom_endpoints,row.endpoints,",'    const ng7=ti===2;\n    same(row.source_axiom_endpoints,ng7?[]:row.endpoints,"Only NG7 has no source axiom query");\n    require(row.source_axiom_query_status===(ng7?"NOT_QUERIED":"ALL_PUBLIC_ENDPOINTS_QUERIED"),"Truthful literal source-query status");');
 line("complete imported caller arities","    same(row.audit_example_arities,",'    same(row.audit_example_arities,row.full_statements.map(s=>s.explicit_arguments),"All exact imported-audit caller arities");');
 line("primary argument and query dimensions","    require(row.primary_explicit_arguments===14",'    require(row.primary_explicit_arguments===[69,14,7,61,26,0][ti]&&row.source_query_tokens.length===[5,1,0,2,1,2][ti],"Exact per-module public arguments and queried source subset");');
 replaceAll("zero prior qualification","No prior high14 or ray14 native attempt or debit","No prior selected Foundation177 or relaxed-witness native attempt or debit",1);
 line("native121 member bijection","  require(expectedSuccess.length===49",'  require(expectedSuccess.length===121&&new Set(expectedSuccess).size===121,"Exact121 native original member set");\n  same(scope.output_contract.native_stage_prefixes,stageNames,"Literal eighteen-stage producer order");\n  same(scope.output_contract.extra_native_members,["foundation177-relaxed-foundation-validation.json","foundation177-relaxed-acceptance.json","attempt-result.json"],"Literal three component receipt members");');
 replaceAll("native raw file bound","Object.keys(raw).length<=49","Object.keys(raw).length<=121",1);
 replaceAll("success inventory diagnostic","Successful output lacks exact49 raw originals: ","Successful output lacks exact121 raw originals: ",1);
 replaceAll("axiom-print function stage kind","function printed(name,row)","function printed(name,row,kind)",1);
 line("raw print queried subset","    keys(out,row.endpoints,",'    keys(out,kind==="compile"?row.source_axiom_endpoints:row.audit_axiom_endpoints,"Exactly the declared qualified source-query or complete imported-audit endpoints");');
 replaceAll("observed print function call","printed(name,row)","printed(name,row,kind)",1);
 line("all18 before after-compiler","  if (observedCompilers[\"after-native\"]) require(",'  if (observedCompilers["after-native"]) require(attempted.length===18 && Object.values(stages).every(r=>r.status==="PASS"),"After-native compiler requires all eighteen passing native stages");');
 replaceAll("parent twelve new texts","parent.new_source_audit_files===4","parent.new_source_audit_files===12",1);
 replaceAll("initial context text","initial1/6","initial1/14");
 line("source/audit subset equality after replay","       if(sr.kind===\"audit\")",'       if(sr.kind==="audit"){\n         const compile=stages[String(sr.number-2).padStart(2,"0")+"-compile"].observed_axioms;\n         keys(compile,sr.row.source_axiom_endpoints,"Exact declared source-query map "+sr.row.module);\n         keys(r.observed_axioms,sr.row.audit_axiom_endpoints,"Exact complete imported-audit map "+sr.row.module);\n         for(const endpoint of sr.row.source_axiom_endpoints)same(compile[endpoint],r.observed_axioms[endpoint],"Same queried source/full imported audit axiom list "+endpoint);\n       }');
 replaceAll("final sequential epoch qualification","Initial1/6 then2/7 then3/8 with immutable Foundation and same-object replay/audit","Initial1/14 then six serial new objects through7/20 with immutable Foundation and same-object replay/audit",1);
 const observationHelper='  function checkAcceptedSourceObservations(fresh,row,compile,audit,label){\n    require(fresh.source_axiom_query_count===row.source_axiom_endpoints.length&&fresh.source_axiom_query_status===row.source_axiom_query_status,label+" literal source-query qualification");\n    same(fresh.source_print_observations,compile.observed_axioms,label+" complete original source print map");\n    same(fresh.source_observed_axioms,row.source_axiom_endpoints.length?compile.observed_axioms:null,label+" unqueried source is NULL, never an axiom-free assertion");\n    require(fresh.observed_axioms_origin==="FULL_IMPORTED_AUDIT_AFTER_SAME_OBJECT_KERNEL_REPLAY",label+" full-audit observation origin");\n    same(fresh.observed_axioms,audit.observed_axioms,label+" complete imported-audit observation map");\n  }\n';
 replaceAll("shared accepted observation guard","  require(obj(attempt.accepted_fresh_modules)",observationHelper+"  require(obj(attempt.accepted_fresh_modules)",1);
 replaceAll("partial current target qualification","Only the two current target objects may be listed","Only the six current target objects may be listed",1);
 line("diagnostic accepted source observation fields","    same(f.observed_axioms,stages[triple[2]].observed_axioms,",'    same(f.observed_axioms,stages[triple[2]].observed_axioms,"Observed module audited axiom map");\n    checkAcceptedSourceObservations(f,row,stages[triple[0]],stages[triple[2]],"Observed completed module "+m);');
 line("full successful eighteen-stage requirement","  require(haveParent&&attempted.length===",'  require(haveParent&&attempted.length===18&&Object.values(stages).every(r=>r.status==="PASS"),"Incomplete successful six-module native scope");');
 const countsStart='  const expectedCounts={fresh_module_count:2,fresh_full_endpoint_count:2,fresh_explicit_arguments:28,';
 const countsEnd='     final_context_objects:3,final_context_files:8,canonical_ledger_entries_added:0,provider_requests_by_component:0};';
 const c0=source.indexOf(countsStart),c1=source.indexOf("\n  for(const[k,v]of Object.entries(expectedCounts))",c0);if(c0<0||c1<0)throw Error("Complete old acceptance count block");
 replaceAll("full six-module acceptance counters",source.slice(c0,c1),
'  const expectedCounts={fresh_module_count:6,fresh_full_endpoint_count:12,fresh_explicit_arguments:177,\n     fresh_primary_explicit_arguments:177,fresh_supplemental_explicit_arguments:0,fresh_full_audit_examples:12,\n     fresh_source_compilations:6,fresh_same_object_replays:6,fresh_full_imported_audits:6,\n     retained_parent_objects:1,retained_parent_context_files:2,retained_prefix_recompilations:0,\n     retained_prefix_replays:0,retained_prefix_audit_reruns:0,other_parent_project_objects_installed:0,\n     final_context_objects:7,final_context_files:20,canonical_ledger_entries_added:0,provider_requests_by_component:0};',1);
 replaceAll("complete final20 epoch qualification","Acceptance same final8 epoch","Acceptance same final20 epoch",1);
 line("strict final7/20","  require(Object.keys(finalEpoch).length===",'  require(Object.keys(finalEpoch).length===20&&Object.keys(finalEpoch).filter(p=>p.endsWith(".olean")).length===7,"Exact final7 objects/20 files");\n  require(a.claim_limit==="Only these twelve exact endpoints. The final relaxed witness does not claim actual196 orbit membership or a global P196 conclusion.","Exact restricted native claim");');
 replaceAll("eighteen references description","Acceptance/attempt six original stage references","Acceptance/attempt eighteen original stage references",1);
 replaceAll("six new accepted consumers description","Exactly two new accepted consumers","Exactly six new accepted consumers",1);
 replaceAll("all public interfaces description","Literal complete14/14 type/call/argument order","Literal complete177 and zero-argument witness type/call/argument order",1);
 line("accepted source and audit observation semantics","    same(fresh.source_observed_axioms,stages[",'    checkAcceptedSourceObservations(fresh,row,stages[String(3*ti+1).padStart(2,"0")+"-compile"],stages[auditName],"Accepted module "+row.module);');
 replaceAll("six observed objects description","Exactly two observed successful objects","Exactly six observed successful objects",1);
 line("final successful source check message","  pass(\"Actual two-module/",'  pass("Actual six-module/twelve-endpoint full177 plus relaxed witness acceptance, exact final20 and zero accepted native reruns");');
 replaceAll("result public counts","explicit_arguments:28,native_stages:6,compiler_observation_count:2","explicit_arguments:177,native_stages:18,compiler_observation_count:2",1);
 replaceAll("result context file counts","parent_context_files:2,initial_context_files:6,final_context_files:8","parent_context_files:2,initial_context_files:14,final_context_files:20",1);
 replaceAll("result object counts","parent_objects:1,final_objects:3","parent_objects:1,final_objects:7",1);
 replaceAll("exact restricted result claims","    explicit_arguments:177,native_stages:18,compiler_observation_count:2,","    explicit_arguments:177,native_stages:18,compiler_observation_count:2,\n    ng7_source_query_status:\"NOT_QUERIED\",relaxed_witness_is_actual196_or_global_P196_claim:false,\n    claim_limit:a.claim_limit,",1);
 return{schema:"p196-foundation177-relaxed-witness-actual-source-construction-v1",status:"SOURCE_CONSTRUCTED_NO_ACTUAL_INVOCATION",before:first,after:retain(source),body:source,pool,stages,stage_count:stages.length,position_count:stages.reduce((n,s)=>n+s.spans.length,0),actual_reader_invocations:0,decoder_invocations:0,fixture_invocations:0,native_invocations:0};
}
