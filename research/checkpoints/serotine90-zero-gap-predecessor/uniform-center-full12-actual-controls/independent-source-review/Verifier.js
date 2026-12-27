"use strict";
function reviewUniformCenterFull12ActualSource(I,U){
 const checks=[];function ok(name,value){if(!value)throw Error("INDEPENDENT_SOURCE_DEFECT: "+name);checks.push({name,status:"PASS"});}
 const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const pin=r=>({bytes:r.bytes,sha256:r.sha256,computed_git_blob:r.computed_git_blob||r.git_blob});
 const identity=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 function whole(w,label){ok("whole bytes "+label,typeof w.body==="string"&&eq(identity(w.body),pin(w.record)));return JSON.parse(w.body);}
 ok("independent source-only input",I.schema==="p196-uniform-center-full12-actual-independent-source-input-v1");
 const A=whole(I.author_source_input,"author complete input"),X=whole(I.author_index,"sole author index"),R=whole(I.author_checks,"existing author1148 result"),AR=whole(I.author_review,"existing author review");
 ok("author evidence reused without invocation",R.check_count===1148&&R.checks.length===1148&&R.checks.every(x=>x.status==="PASS")&&X.source_gate.invocations===1&&X.source_gate.failures===0);
 ok("exact selected author record",X.selected.verifier.computed_git_blob==="2acd352e158e38a605e9d9d97e6cc0457a6c0b06"&&X.selected.template.computed_git_blob==="b5bb09c6a626b246180e49a92b8369c1c1fcff19");
 const V=whole(A.full_inverse,"four complete source pairs"),P=V.pool;
 for(const[sha,w]of Object.entries(P))ok("whole inverse body "+sha,eq(identity(w.body),pin(w.record))&&sha===w.record.computed_git_blob);
 for(const[k,r]of Object.entries(A.selected))ok("selected current source "+k,eq(r,X.selected[k])&&eq(P[r.computed_git_blob].record,r));


 for(const pair of V.pairs){
   let body=P[pair.before.body_ref].body;
   ok("pair before "+pair.role,eq(identity(body),pair.before.record));
   for(const[n,s]of pair.stages.entries()){
     if(!eq(identity(body),s.before_record))throw Error("Stage before "+pair.role+n);
     const old=body,positions=[...s.positions].sort((a,b)=>a.offset_utf16-b.offset_utf16);let previous=-1;
     for(const p of positions){if(!Number.isSafeInteger(p.offset_utf16)||p.offset_utf16<previous||body.slice(p.offset_utf16,p.offset_utf16+p.before.length)!==p.before||U.utf8Encode(body.slice(0,p.offset_utf16),33554432).length!==p.offset_utf8)throw Error("Position "+pair.role+n);previous=p.offset_utf16+p.before.length;}
     for(const p of [...positions].reverse())body=body.slice(0,p.offset_utf16)+p.after+body.slice(p.offset_utf16+p.before.length);
     if(!eq(identity(body),s.after_record))throw Error("Stage after "+pair.role+n);
     let restored=body,shift=0;const reversed=[];
     for(const p of positions){reversed.push({offset:p.offset_utf16+shift,before:p.after,after:p.before});shift+=p.after.length-p.before.length;}
     for(const p of reversed.reverse()){if(restored.slice(p.offset,p.offset+p.before.length)!==p.before)throw Error("Inverse position");restored=restored.slice(0,p.offset)+p.after+restored.slice(p.offset+p.before.length);}
     ok(pair.role+" complete forward/backward stage"+n,restored===old);
   }
   ok("whole pair after "+pair.role,body===P[pair.after.body_ref].body&&eq(identity(body),pair.after.record));
 }
 ok("exact4/155/171 inverse",V.pairs.length===4&&V.pairs.reduce((n,p)=>n+p.stages.length,0)===155&&V.pairs.reduce((n,p)=>n+p.stages.reduce((m,s)=>m+s.positions.length,0),0)===171);
 const H=P[A.selected.verifier.computed_git_blob].body,T=JSON.parse(P[A.selected.template.computed_git_blob].body),K=JSON.parse(P[A.selected.contract.computed_git_blob].body),recipe=P[A.selected.recipe.computed_git_blob].body;
 const donor=P["66bcbd42ae96d944edc79f02e3f726e00729099d"].body;
 const N=whole(T.fixed_scope,"fixed uniform scope"),B=whole(T.fixed_binding_template,"fixed uniform inactive"),FA=whole(T.fixed_foundation_authority,"historical Foundation authority");
 whole(T.fixed_admitted25_root,"historical accepted25 Root");whole(T.fixed_admitted25_peer,"historical accepted25 peer");


 const PI=whole(A.producer_source_input,"complete producer source input"),producerRows=Object.values(PI.complete_inverse.pool),producer=producerRows.find(x=>x.record.computed_git_blob==="8661f05a7e99acbb2527c4f816bd463d3dbceff1");
 ok("whole exact native producer",!!producer&&eq(identity(producer.body),PI.selected.controller));const PC=producer.body;
 for(const name of ["producer_index","producer_peer_index","producer_peer_review","producer_output_contract","producer_api"])whole(A[name],name);
 ok("literal generic decoder",eq(identity(A.generic_decoder.body),A.generic_decoder.record)&&A.generic_decoder.record.computed_git_blob==="f0b23dd08e96aaad9b3dd705396340ac211bfee1");
 ok("producer8661/75aadd/ad4b unchanged",PI.selected.controller.computed_git_blob==="8661f05a7e99acbb2527c4f816bd463d3dbceff1"&&PI.selected.scope.computed_git_blob==="75aadd47e1d36f5d790c9f450d8b5be10318a68a"&&PI.selected.inactive.computed_git_blob==="ad4b9f4b5e57f791f56bca73e2455c25ed5b5668");
 const target=N.targets[0];
 ok("one module one full12",N.targets.length===1&&target.endpoints.length===1&&target.full_statements.length===1&&target.full_statements[0].explicit_arguments===12&&eq(target.audit_example_arities,[12]));
 ok("exact qualified endpoint",target.endpoints[0]==="P196.Direct196Nongrowth.GroupThreeCenteredFutureProfile.centered_four_family_seven_steps");
 ok("complete full type/call in contract",eq(K.full_interfaces[0].full_statements,target.full_statements)&&eq(K.full_interfaces[0].endpoints,target.endpoints));
 ok("literal source/audit",pin(target.source).computed_git_blob==="4a2326e2e4e784e724c4b5688ea2e4adccf5381d"&&pin(target.audit).computed_git_blob==="1b7359bcc99fff345b52769e8be652fa9a78ce39");
 ok("only Foundation import",eq(target.imports,["P196.Foundations.LychrelDigitSums"])&&N.infrastructure.length===0);
 ok("NOT_QUERIED phase distinction",eq(target.source_axiom_endpoints,[])&&eq(target.source_print_names,[])&&target.source_axiom_query_status==="NOT_QUERIED"&&eq(target.audit_axiom_endpoints,target.endpoints));
 ok("no target native acceptance/prior",target.source_native_acceptance===null&&target.prior_native_attempts===0);
 ok("strict1/2 to1/4 to2/5",N.counts.retained_parent_objects===1&&N.counts.retained_parent_context_files===2&&N.counts.initial_context_objects===1&&N.counts.initial_context_files===4&&N.counts.final_context_objects===2&&N.counts.final_context_files===5);
 ok("literal historical Foundation schema",FA.schema==="p196-root179-critical-ancestry3-foundation-authority-v1"&&pin(T.fixed_foundation_authority.record).computed_git_blob==="13e2d761d4eebec5942198e0fe67983e635ff06e");
 ok("exact historical source/object",pin(N.foundation.source).computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&pin(N.foundation.object).computed_git_blob==="63f80c5d3211e3835241337b7622593246519fb3");


 const external=["host_controller_record","host_run_binding_record","original_job_log_record","decoder_record","binding_decoder_record","host_source_review","host_actual_output_review","source_commit","base_commit","run_id","job_id","attempt","terminal_outcome","workflow_name","job_name","os_defpath","runner_temp","component_binding_original","foundation_copy_original","current_carrier_expected","materialization_paths","raw_file_records"];
 ok("exact22 external names",eq(Object.keys(T.external_expected).sort(),external.sort()));
 for(const name of external)ok("current NULL "+name,T.external_expected[name]===null);
 ok("current originals not fabricated",T.raw_files===null||eq(T.raw_files,{}));
 ok("all author current slotsNULL",Object.values(A.current).every(x=>x===null)&&Object.values(K.current).every(x=>x===null));
 for(const name of ["outer_export_schema","outer_export_prefix","outer_transfer_ids","outer_member_names","outer_decoder_source","outer_decoder_owner"])ok("future outer protocol not guessed "+name,K.separate_host_originals[name]===null);
 ok("only binding plus Foundation copy",K.separate_host_originals.required_originals===2&&K.separate_host_originals.native_raw_members_added===0&&eq(K.separate_host_originals.materialization_paths,["input_root","runtime_root","whole_current_carrier_custody"]));
 const success=new Set(N.output_contract.extra_native_members);
 for(const phase of ["before-native","after-native"]){const name="compiler-"+phase;success.add(name+".json");for(const leaf of ["started.json","process-result.json","stdout.bin","stderr.bin"])success.add("stages/"+name+"/"+leaf);}
 for(const name of N.output_contract.native_stage_prefixes){for(const leaf of ["started.json","process-result.json","stdout.bin","stderr.bin"])success.add("stages/"+name+"/"+leaf);for(const root of ["stage-inputs","stage-results"])success.add(root+"/"+name+".json");}
 ok("exact31 success original names",success.size===31&&eq([...success].sort(),K.native_raw.success_members)&&K.native_raw.complete_success_files===31&&N.output_contract.success_raw_members===31);
 ok("only3 native stages",eq(N.output_contract.native_stage_prefixes,["01-compile","02-replay","03-audit"])&&K.scope.native_stages===3&&K.scope.compiler_observations===2);
 ok("fixed31 exporter bounds",N.exporter_limits.raw_export_max_files===31&&N.exporter_limits.raw_export_chunk_bytes===32768&&K.native_raw.generic_decoder_per_file_recovery_cap===8388608);
 ok("no recovery bound inflation",K.native_raw.verifier_stream_cap===16777216&&K.native_raw.verifier_JSON_cap===8388608&&K.native_raw.recovery_bound_not_silently_enlarged===true);
 ok("one1200 group prior0",eq(N.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&eq(N.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0}));
 ok("nominal1800 finite8GiB and oneCPU",N.limits.overall_wall_seconds===1800&&N.limits.overall_cpu_seconds===1800&&N.limits.virtual_memory_bytes===8589934592&&N.limits.threads===1&&N.limits.per_audit_wall_seconds===60);
 ok("allowed ordinary axioms",eq([...N.allowed_axioms].sort(),["Classical.choice","Quot.sound","propext"]));
 ok("policy contract NOT_QUERIED",K.semantics.source_axiom_query_status==="NOT_QUERIED"&&K.semantics.source_observed_axioms===null&&eq(K.semantics.source_print_observations,{}));
 ok("policy contract prohibits source/audit equality",K.semantics.source_and_audit_axiom_maps_are_not_equated===true&&K.semantics.same_query_semantics_required_in_successful_and_diagnostic_accepted_maps===true&&K.semantics.empty_source_print_map_does_not_claim_empty_dependency_set===true);
 ok("scope claims stay generic",K.scope.actual196_occurrence_or_global_P196_claim===false&&K.scope.old25_context_restored===false&&K.scope.other24_parent_objects_imported===0);
 const sourceGuards=[
 ["phase-specific query set",'const expected=kind==="compile"?row.source_axiom_endpoints:row.audit_axiom_endpoints;'],
 ["empty source query NOT_QUERIED",'row.source_axiom_query_status==="NOT_QUERIED"&&expected.length===0'],
 ["whole selected full12 type",'same(fresh.full_statements,row.full_statements,'],
 ["all raw byte identity",'U.assertIdentity(U.rawIdentity(bytes),p,name+" exact original bytes")'],
 ["lossless original JSON",'U.parseLosslessJSON(U.utf8Decode(bytes))'],
 ["exact fingerprint fields",'["bytes","sha256","git_blob","device","inode","mode","size","mtime_ns","ctime_ns","links"]'],
 ["bounded exact decimal arithmetic",'let n = BigInt(m[2] + (m[3] || ""))'],
 ["canonical raw base64",'U.decodeCanonicalBase64(item.base64)'],
 ["complete offset parts",'require(offset===p.bytes,"Incomplete original parts")'],
 ["whole external raw equality",'keys(input.raw_files,Object.keys(e.raw_file_records)'],
 ["both actual copy originals",'obj(e.component_binding_original)&&obj(e.foundation_copy_original)'],
 ["copy receipt matches native binding",'pinned(e.foundation_copy_original.record,binding.foundation_copy_receipt_record'],
 ["copy exact historical pair",'same(copy.copied_files,scope.foundation_context'],
 ["external current physical carrier",'pinned(binding.current_carrier_record,e.current_carrier_expected'],
 ["only3 external local paths",'["input_root","runtime_root","whole_current_carrier_custody"]'],
 ["zero copy native acceptance",'copy.native_acceptance_claimed===false'],
 ["current execution external join",'same(binding[k],e[k],"External/current binding "+k)'],
 ["strict full binding fields",'keys(binding,Object.keys(inactive)'],
 ["source identity fixed8661",'git_blob:"8661f05a7e99acbb2527c4f816bd463d3dbceff1"'],
 ["no historical epoch substitute",'historical25_context_restored:false'],
 ["strict stdout compiler version",'Strict stdout version'],
 ["both compiler observations",'keys(observedCompilers,["before-native","after-native"]'],
 ["same exact compiler epoch",'"Unchanged exact compiler executable epoch"'],
 ["same dependency epoch",'same(r.direct_dependency_objects[dep],r.context_before[dep.replace(/\\./g,"/")+".olean"]'],
 ["same context compile/replay",'same(compiled.context_after,replayed.context_before'],
 ["same context replay/audit",'same(replayed.context_after,audited.context_before'],
 ["compile only adds object",'keys(after,[...Object.keys(epoch),path]'],
 ["no parent object overwrite",'require(!own(epoch,path)'],
 ["failure never full admission",'status:"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION"'],
 ["failure credit explicitly false",'full_component_admission:false'],
 ["success remains host admission pending",'MATCHED_UNIFORM_CENTER_FULL12_COMPONENT_ORIGINALS_PENDING_ROOT_HOST_ADMISSION'],
 ["no archive/binary claim",'binary_payloads_acquired_or_authenticated_by_this_verifier:false']
 ];
 for(const[name,needle]of sourceGuards)ok("actual source guard "+name,H.includes(needle));


 const queryGuards=[
  'record.source_axiom_query_count===0&&record.source_axiom_query_status==="NOT_QUERIED"&&record.source_observed_axioms===null',
  'same(record.source_print_observations,compiled.observed_axioms',
  'same(record.source_print_observations,{}',
  'record.dependency_observation_origin==="IMPORTED_FULL12_AUDIT_AFTER_SAME_OBJECT_KERNEL_REPLAY"',
  'keys(audited.observed_axioms,row.audit_axiom_endpoints',
  'same(record.observed_axioms,audited.observed_axioms',
  'compiled.status==="PASS"&&replayed.status==="PASS"&&audited.status==="PASS"',
  'checkUniformAcceptedQuery(f,row,stages[triple[0]],stages[triple[1]],stages[triple[2]],"Diagnostic accepted module',
  'checkUniformAcceptedQuery(fresh,row,stages[String(3*ti+1).padStart(2,"0")+"-compile"]',
  'source_axiom_query_status:"NOT_QUERIED",source_observed_axioms:null,source_print_observations:{}'
 ];
 for(const[n,needle]of queryGuards.entries())ok("complete success/diagnostic query guard"+n,H.includes(needle));
 for(const needle of ['"source_observed_axioms": None','"source_print_observations": observations["compile"]','"dependency_observation_origin": "IMPORTED_FULL12_AUDIT_AFTER_SAME_OBJECT_KERNEL_REPLAY"','"observed_axioms": observations["audit"]','self.observed_compiler("after-native")','"fresh_full_endpoint_count": 1','"fresh_explicit_arguments": 12','"current_measured_child_cpu_seconds": cpu'])ok("literal native producer field "+needle,PC.includes(needle));
 ok("full success costs are1200 bounded",H.includes('checkCosts(a.native_costs,"Acceptance",true)')&&H.includes('between(r.current_wall_seconds,0,availableGroupWall')&&H.includes('between(r.current_measured_child_cpu_seconds,0,availableGroupCPU'));
 ok("final measured CPU not guessed",H.includes("final_cpu_measurement:a.native_costs.current_measured_child_cpu_seconds")&&H.includes("aggregate_native_wall_lexeme:numericLexeme(a.native_costs.current_wall_seconds)"));
 ok("diagnostic-only partial maps",H.includes("diagnostic_accepted_fresh_modules:attempt.accepted_fresh_modules")&&H.includes("partial_object_presence_is_not_acceptance===true"));
 ok("no canonical ledger or replay-key invention",H.includes("canonical_replay_key:null,canonical_ledger_entries_added:0")&&H.includes("f.canonical_replay_key===null&&f.ledger_written===false&&f.trace===null"));
 ok("future outer required",recipe.includes("Wait for a separately reviewed uniform outer host")&&recipe.includes("Do not choose an old critical3 carrier"));
 ok("source query qualification in recipe",recipe.includes("does not assert that the theorem has no axioms")&&recipe.includes("These maps must not be equated"));
 ok("outer authority cannot be synthesized",K.semantics.native_matching_is_not_outer_archive_authentication===true&&K.semantics.binary_payload_or_archive_inspection_not_claimed===true);
 ok("no source correction required",eq(A.selected,X.selected.verifier?{verifier:X.selected.verifier,template:X.selected.template,contract:X.selected.contract,recipe:X.selected.recipe}:{}));
 ok("author gates and current invocations remain0",Object.values(A.operations).every(x=>x===0)&&Object.values(I.operations).every(x=>x===0));
 return {schema:"p196-uniform-center-full12-actual-independent-source-checks-v1",status:"PASS_SOURCE_ONLY_NO_ACTUAL_OR_FIXTURE_INVOCATION",check_count:checks.length,checks,selected:A.selected,author_result_reused:I.author_checks.record,author1148_reruns:0,inverse:{pairs:4,stages:155,positions:171,record:A.full_inverse.record},scope:{modules:1,endpoints:1,arguments:12,native_stages:3,native_originals:31,external_fields:22,all_external_fields_null:true,initial_context:[1,4],final_context:[2,5],accepted_restoration:[1,2]},query_policy:{source:"NOT_QUERIED",source_observed_axioms:null,source_print_observations:{},audit_origin:"IMPORTED_FULL12_AUDIT_AFTER_SAME_OBJECT_KERNEL_REPLAY",both_success_and_diagnostic_checked:true},concrete_source_defects:[],source_corrections:0,operations:I.operations,authorship_disclosure:"CurrentGaps authored the uniform native producer and its earlier ancestry baseline. StripStates authored this distinct actual-data reader. This review is independent of the new reader authorship; no mathematical proof review or native execution was repeated.",current_outcome:null};
}
