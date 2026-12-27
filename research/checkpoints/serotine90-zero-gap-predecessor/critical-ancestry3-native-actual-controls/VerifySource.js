/* Pure source gate. No actual verifier, decoder, fixture, provider, native process, or prior gate is invoked. */
function checkCriticalAncestry3ActualVerifierSource(input,U) {
 const checks=[];
 function need(v,n){if(!v){const e=Error(n);e.completed_checks=checks;throw e;}checks.push({name:n,status:"PASS"});}
 const eq=(a,b,n)=>need(U.equalLosslessValues(a,b),n);
 const norm=r=>({bytes:r.bytes,computed_git_blob:r.git_blob||r.computed_git_blob,sha256:r.sha256});
 function auth(w,n,g){need(w&&typeof w.body==="string"&&w.record,n+" whole body");eq(U.rawIdentity(U.utf8Encode(w.body,33554432)),norm(w.record),n+" bytes/Git/SHA");if(g)need(norm(w.record).computed_git_blob===g,n+" selected pin");return w.body;}
 const js=(w,n,g)=>JSON.parse(auth(w,n,g));
 const has=(s,q,n)=>need(s.includes(q),n);
 const no=(s,q,n)=>need(!s.includes(q),n);
 function span(s,a,b,n){const i=s.indexOf(a),j=s.indexOf(b,i+a.length);need(i>=0&&j>i,n+" exact boundaries");return s.slice(i,j);}
 need(input.schema==="p196-critical-ancestry3-native-actual-controls-source-input-v1","Exact source input schema");
 for(const[k,v]of Object.entries(input.operations))need(v===0,"No executed "+k);
 for(const k of ["current_execution","current_LOG","current_native_originals","current_separate_originals","current_foundation_copy","current_result"])need(input[k]===null,"Unobserved "+k);
 const inv=js(input.inverse,"Complete four-file inverse","d446df7114e552567bb6f6b210da7656003a3879");
 eq(inv.counts,{files:4,derivations:2,creations:2,stages:30,positions:30},"Exact4/30/30 construction");
 const selected={},old={};
 function pair(p,n,expectedBefore){
  const before=auth(p.before,n+" before"),after=auth(p.after,n+" after");
  if(expectedBefore)need(before===expectedBefore,n+" exact predecessor body");
  let f=before;
  for(const s of p.stages){need(Number.isSafeInteger(s.offset)&&s.offset>=0&&typeof s.removed==="string"&&typeof s.inserted==="string",n+" positioned "+s.label);need(f.slice(s.offset,s.offset+s.removed.length)===s.removed,n+" removed "+s.label);f=f.slice(0,s.offset)+s.inserted+f.slice(s.offset+s.removed.length);}
  need(f===after,n+" full forward");
  let r=after;
  for(const s of [...p.stages].reverse()){need(r.slice(s.offset,s.offset+s.inserted.length)===s.inserted,n+" inverse "+s.label);r=r.slice(0,s.offset)+s.removed+r.slice(s.offset+s.inserted.length);}
  need(r===before,n+" full reverse");
  return after;
 }
 for(const p of inv.pairs){pair(p,p.path);const leaf=p.path.split("/").pop();selected[leaf]=p.after;old[leaf]=p.before;}
 eq(inv.pairs.map(p=>p.stages.length),[25,2,2,1],"Exact construction stages");
 const owner=js(input.owner_amendment,"Exact final outer-owner amendment","bdc97435741474583b54030aa9533549e1f941a5");
 eq(owner.counts,{files:2,stages:2,positions:2},"Two metadata-only ownership positions");
 for(const p of owner.pairs){const leaf=p.path.split("/").pop();pair(p,p.path+" owner",selected[leaf].body);need(p.stages.length===1,"Single ownership span "+leaf);selected[leaf]=p.after;}
 const code=auth(selected["VerifyNativeActual.js"],"Final native actual reader","66bcbd42ae96d944edc79f02e3f726e00729099d");
 const template=js(selected["NativeInput.template.json"],"Final NULL input","777427411ddad6039cc3fd50e9f43d673c9bc80a");
 const contract=js(selected["OutputContract.json"],"Final output contract","f764f2bf14df279111af8bf1f0caf12195ea2a2a");
 auth(selected["InputRecipe.md"],"Final input recipe","f77d2e0f7f4e278b705c7845632fa71f6b80a42d");
 need(typeof Function(code)==="function","Reader syntax constructed without invocation");
 no(code,"tools.","No tool operation");no(code,"await fetch(","No network operation");
 no(code,"decodeOriginal18NativeRaw(","No decoder invocation");no(code,"verifyFoundationFull93Actual(","No donor actual invocation");
 const donor=auth(old["VerifyNativeActual.js"],"Literal donor700a","700a3565e532a00d2466a35fed6d2b1cc6043810");
 auth(old["NativeInput.template.json"],"Literal donor7640","7640f08e03f68b57db9dc355da3e56042412a59a");
 const src=js(input.complete_native_and_outer_source_input,"Complete native and outer bodies","f54a7eda3965e28d2af86021eb2425131b204c03"),pool=src.inverse.pool;
 need(Object.keys(pool).length===49,"All49 inherited complete source bodies");
 for(const[g,w]of Object.entries(pool))auth(w,"Pool "+g,g);
 function get(ref,n){const g=typeof ref==="string"?ref:ref.body_ref||ref.git_blob||ref.computed_git_blob;need(pool[g],n+" pool closure");return auth(pool[g],n,g);}
 const native=get(src.native.controller,"Native b9b2"),scope=JSON.parse(get(src.native.scope,"Scope e0a")),inactive=JSON.parse(get(src.native.inactive,"Inactive d216"));
 need(src.native.controller.body_ref==="b9b2bc84d84000076dd5ae0182e6e7ce0e767464"&&src.native.scope.body_ref==="e0a1225ace0de40d1951a16058f9a1fc9fba61eb"&&src.native.inactive.body_ref==="d21657b1df0faacb9db44839eab82a5d9d1cbaa3","Frozen native triplet");
 js(input.outer_index_basis,"Historical interface index","2a07f57677d639dab357090f44a79d3d753a7393");
 js(input.selected_outer_index,"Final outer index","3796080a68d1f632b8cf8c8e898ccedb991a9839");
 const amend=js(input.selected_outer_lookup_source_input,"Whole selected outer lookup amendment","bd83bce15db4b89c85c59a57f85e27c49a5c864b");
 for(const k of ["controller","scope","inactive"])need(auth(amend.native[k],"Amendment literal native "+k)===get(src.native[k],"Native "+k),"Outer lookup leaves native "+k+" literal");
 const outer=js(input.literal_outer_output_contract,"Literal outer output contract","7678845f49cc8091952d15eab6603a0e3bfe214d");
 js(input.literal_outer_api,"Literal outer API","b0804c66e0da4ce8943e69704441691b4c48ca28");
 const hp=amend.inverse.pairs.find(p=>norm(p.after.record).computed_git_blob==="1d5cb8349ad8187de7fb8cef55fdcbb43fb2361b");
 need(hp,"Whole selected corrected outer host");const host=auth(hp.after,"Selected outer host","1d5cb8349ad8187de7fb8cef55fdcbb43fb2361b");
 has(host,"compact320-foundation-runtime-view.json","Actual corrected receipt filename");
 eq(contract.producer.selected_outer_successor.index,norm(input.selected_outer_index.record),"Final contract binds corrected outer source");
 need(contract.producer.outer_actual_control_owner==="ZeroGapReview"&&contract.producer.outer_actual_verifier===null,"Exact separate actual-control ownership");
 eq(contract.producer.native_component_root_source_review,norm(src.native.root_source_review.record),"Existing source review reused without rerun");
 const externals=["host_controller_record","host_run_binding_record","original_job_log_record","decoder_record","binding_decoder_record","host_source_review","host_actual_output_review","source_commit","base_commit","run_id","job_id","attempt","terminal_outcome","workflow_name","job_name","os_defpath","runner_temp","component_binding_original","foundation_copy_original","current_carrier_expected","materialization_paths","raw_file_records"];
 need(template.schema==="p196-critical-ancestry3-actual-input-v1"&&Object.keys(template.raw_files).length===0,"No current native originals in template");
 eq(Object.keys(template.external_expected).sort(),externals.slice().sort(),"Exactly22 mandatory externals");
 for(const k of externals)need(template.external_expected[k]===null,"NULL external "+k);
 for(const[k,r]of [["fixed_scope",src.native.scope.record],["fixed_binding_template",src.native.inactive.record],["fixed_foundation_authority",scope.foundation_authority.record],["fixed_admitted25_root",scope.foundation_authority.root_admission_record],["fixed_admitted25_peer",scope.foundation_authority.independent_review_record]]){
  auth(template[k],"Fixed wrapper "+k);eq(norm(template[k].record),norm(r),"Exact fixed pin "+k);need(template[k].body===get(r,"Whole fixed "+k),"Whole fixed bytes "+k);
 }
 eq(norm(template.source_verifier),norm(selected["VerifyNativeActual.js"].record),"Template selects final native reader");
 need(template.source_entry==="verifyCriticalAncestry3Actual","Correct new native entry");

 eq(scope.targets.map(r=>r.full_statements.map(x=>x.explicit_arguments)),[[6,6],[5,5,0],[5]],"Six exact full arities including zero");
 eq(scope.targets.map(r=>r.endpoints.length),[2,3,1],"Exact2/3/1 endpoint grouping");
 eq(scope.infrastructure,[],"No infrastructure compile");eq(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Cumulative1200 group");eq(scope.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0},"Prior0 target budget");
 need(scope.limits.virtual_memory_bytes===8589934592&&scope.limits.one_cpu===true&&scope.limits.threads===1&&scope.limits.default_stack_unchanged===true,"Exact8GiB oneCPU default stack");
 need(scope.limits.overall_wall_seconds===1800&&scope.limits.overall_cpu_seconds===1800,"Nominal1800 retained under stricter group");
 eq(scope.allowed_axioms,["Classical.choice","Quot.sound","propext"],"Literal standard axioms");
 need(scope.counts.retained_parent_objects===1&&scope.counts.retained_parent_context_files===2&&scope.counts.initial_context_objects===1&&scope.counts.initial_context_files===8&&scope.counts.final_context_objects===4&&scope.counts.final_context_files===11,"Exact1/2 then1/8 then4/11 context");
 eq(Object.keys(scope.foundation_context).sort(),[scope.foundation.context_source,scope.foundation.context_object].sort(),"Only Foundation source/object pair");
 for(const r of scope.fixed_input_files)need(r.record===undefined&&Number.isSafeInteger(r.bytes)&&r.git_blob,"Flat source identity "+r.path);
 has(code,'pinned(fixed,row.source,"Fixed/selected source identity")',"Flat record reader matches literal scope");no(code,"pinned(fixed.record","No stale nested-record lookup");
 let argCount=0,endpointCount=0;
 for(const[i,r]of scope.targets.entries()){
  const source=get(r.source,"Complete source "+r.module),audit=get(r.audit,"Complete audit "+r.module);
  eq(r.imports,[i===0?scope.foundation.module:scope.targets[i-1].module],"Selected import "+r.module);
  eq([...source.matchAll(/^import\s+([^\r\n]+)/gm)].map(m=>m[1].trim()),r.imports,"Actual source import "+r.module);
  eq(r.source_axiom_endpoints,r.endpoints,"All source endpoints queried "+r.module);eq(r.audit_axiom_endpoints,r.endpoints,"All audit endpoints queried "+r.module);
  eq([...source.matchAll(/^#print axioms\s+([^\s]+)/gm)].map(m=>m[1]),r.source_print_names,"Exact source print names "+r.module);
  eq([...audit.matchAll(/^#print axioms\s+([^\s]+)/gm)].map(m=>m[1]),r.audit_axiom_endpoints,"Exact audit print names "+r.module);
  need(r.prior_native_attempts===0&&r.source_native_acceptance===null,"No prior native claim "+r.module);
  need(r.supplemental_explicit_arguments===0&&r.supplemental_statements.length===0&&r.audit_examples===r.endpoints.length,"Exact primary full examples "+r.module);
  for(const st of r.full_statements){
   has(source,st.public_header,"Complete public header "+st.endpoint);has(audit,st.full_block,"Complete imported block "+st.endpoint);has(audit,st.full_call,"Complete explicit call "+st.endpoint);
   need(st.arguments.length===st.explicit_arguments&&st.argument_names.length===st.explicit_arguments,"Full caller count "+st.endpoint);eq(st.arguments.map(a=>a.name),st.argument_names,"Full caller order "+st.endpoint);
   need(st.audit_git_blob===r.audit.git_blob,"Exact audit identity "+st.endpoint);argCount+=st.explicit_arguments;endpointCount++;
  }
  const cr=contract.full_interfaces[i];for(const k of Object.keys(cr))eq(cr[k],r[k],"Contract literal "+r.module+" "+k);
 }
 need(argCount===27&&endpointCount===6,"Six full endpoints27 arguments");
 const fa=JSON.parse(template.fixed_foundation_authority.body),hr=JSON.parse(template.fixed_admitted25_root.body),hpast=JSON.parse(template.fixed_admitted25_peer.body);
 eq(fa.runtime,scope.runtime,"Historical exact R95 runtime");eq(fa.compact_record,scope.foundation_authority.compact_record,"Historical compact identity");
 need(fa.current_carrier===null&&fa.current_copy_receipt===null&&fa.current_native_execution===null,"No fabricated current Foundation copy");
 need(Object.keys(hr.retained_context).length===60&&Object.keys(hpast.final60_context).length===60&&Object.keys(hpast.final25_objects).length===25,"Complete old25/60 authority retained only as history");
 for(const[p,r]of Object.entries(scope.foundation_context)){eq(norm(hr.retained_context[p]),norm(r),"Historical Root exact Foundation bytes "+p);eq(norm(hpast.final60_context[p]),norm(r),"Historical peer exact Foundation bytes "+p);}
 has(code,"const value=JSON.parse(w.body)","Authored authority JSON only after complete raw authentication");has(code,"U.parseLosslessJSON(body)","Current original JSON parsed losslessly");
 has(code,"historical25_context_restored:false","No old25 restoration");has(code,"other24_parent_objects_imported:0","No other24 imported objects");
 const expected=["critical-ancestry3-foundation-validation.json","critical-ancestry3-acceptance.json","attempt-result.json"],stages=[],processes=["compiler-before-native"];
 for(let i=0;i<3;i++)for(let k=0;k<3;k++){const n=String(3*i+k+1).padStart(2,"0")+"-"+["compile","replay","audit"][k];stages.push(n);processes.push(n);}
 processes.push("compiler-after-native");
 for(const n of processes){for(const leaf of ["started.json","process-result.json","stdout.bin","stderr.bin"])expected.push("stages/"+n+"/"+leaf);if(n.startsWith("compiler-"))expected.push(n+".json");else expected.push("stage-inputs/"+n+".json","stage-results/"+n+".json");}
 need(expected.length===67&&new Set(expected).size===67,"Derived complete67 originals");
 eq(expected.slice().sort(),contract.native_raw.success_members,"Contract native67 map");eq(expected.slice().sort(),outer.native.success_members,"Outer native67 map");
 eq(stages,scope.output_contract.native_stage_prefixes,"Literal nine stage prefixes");eq(contract.native_raw.original_native_record_names,scope.output_contract.extra_native_members,"Literal three extra receipts");
 has(native,'len(self.raw_exporter.completed) == 67',"Producer success requires complete67");
 has(code,"expectedSuccess.length===67&&new Set(expectedSuccess).size===67","Reader exact67 set");
 has(code,'if (e.terminal_outcome==="SUCCESS") require(missingSuccess.length===0',"Missing successful originals fail closed");has(code,'require(expectedSuccess.includes(name)',"Unexpected native original fails closed");
 const separate=contract.separate_host_originals;
 eq(separate.members,["receipts/current-component-binding.json","receipts/foundation-copy.original.json"],"Current binding plus Foundation copy, no second binding");
 need(separate.prefix==="ANCESTRY3_HOST_BINDING"&&separate.schema==="p196-critical-ancestry3-host-original-binding-copy-export-v1","Exact separate raw prefix/schema");
 eq(separate.transfer_ids,[9100000000,9100000001],"Exact separate transfer IDs");
 need(separate.maximum_files===2&&separate.native_raw_members_added===0&&separate.original_bytes_rewritten===0&&separate.missing_originals_synthesized===0,"No native67 alteration or original synthesis");
 need(separate.chunk_raw_bytes===12288&&separate.chunk_base64_bytes===16384&&separate.per_file_bytes===1048576&&separate.total_original_bytes===2097152&&separate.console_bytes===4194304&&separate.wall_seconds===20,"Bounded complete separate original export");
 need(separate.header_run_id_and_attempt_are_environment_strings===true,"Exact original header string types");
 for(const q of ["foundation_copy_receipt_record","current_copy_receipt_record","copied_files","materialization_paths","current_carrier_expected"])has(code,q,"Exact external copy interface "+q);
 has(code,'same(copy.copied_files,scope.foundation_context',"Complete exact two-file current copy table");
 has(code,'pinned(e.foundation_copy_original.record,binding.foundation_copy_receipt_record',"Whole copy to current binding join");
 has(code,'pinned(parent.current_copy_receipt_record,e.foundation_copy_original.record',"Whole copy to native validation join");
 has(code,'pinned(a.current_copy_receipt_record,e.foundation_copy_original.record',"Whole copy to native acceptance join");
 has(code,'keys(binding,Object.keys(inactive)',"Exact native binding schema");
 has(code,'require(new Set(Object.values(e.materialization_paths)).size===3',"Three distinct materialization paths");
 has(code,'binding[k].startsWith(e.runner_temp+"/")',"Materialization under exact runner root");
 has(code,'pinned(binding.current_carrier_record,e.current_carrier_expected',"Genuine current carrier record required");
 has(code,'host_custody_or_archive_authenticated_by_this_verifier:false',"No archive-inspection claim");
 has(code,'binary_payloads_acquired_or_authenticated_by_this_verifier:false',"No binary-object-inspection claim");

 for(const[a,b,n]of [
 ["  const numericLexeme = x => {","  require(obj(input)","Lossless exact numbers/full fingerprints"],
 ["  require(obj(input.raw_files)","  const missingSuccess=","Canonical raw transport/lossless parsing"],
 ["  function checkProcess(","  function printed(","Strict actual process/environment/resources"]]){
  need(span(code,a,b,n+" selected")===span(donor,a,b,n+" donor"),n+" unchanged complete body");
 }
 const selectedPrinted=span(code,"  function printed(","  const attempted=","Selected axiom parser"),donorPrinted=span(donor,"  function printed(","  const attempted=","Donor axiom parser");
 need(selectedPrinted.replace("Exactly the qualified ancestry3 target endpoints","Exactly the qualified full93 target endpoints")===donorPrinted,"Axiom parser literal except scope label");
 const costs=span(native,"    def measured_costs(self):","    def prepare(self):","Literal new measured costs");
 for(const k of ["prior_wall_seconds","prior_cpu_seconds","current_wall_seconds","current_measured_child_cpu_seconds","wall_cap_seconds","cpu_cap_seconds"]){has(costs,'"'+k+'"',"Producer cost field "+k);has(code,'"'+k+'"',"Reader cost field "+k);}
 no(code,"aggregate_native_wall_seconds","No obsolete donor acceptance-cost key");
 has(code,'checkCosts(a.native_costs,"Acceptance",true)',"Strict cumulative1200 acceptance bounds");
 has(code,'attempt.native_costs.current_wall_seconds,a.native_costs.current_wall_seconds',"Actual attempt wall follows acceptance");
 has(code,'attempt.native_costs.current_measured_child_cpu_seconds,a.native_costs.current_measured_child_cpu_seconds',"Actual attempt measured CPU follows acceptance");
 has(code,'["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]',"Literal strict compiler flags");
 has(code,'byStage[name].kind==="audit"?60:1800',"Audit60 and cumulative remaining controls");
 has(code,'start.virtual_memory_bytes===8589934592',"Actual8GiB bound");has(code,'start.cpu_affinity.length===1',"Actual one CPU");
 has(code,'keys(observedCompilers,["before-native","after-native"]',"Both compiler originals mandatory on success");
 has(code,'observedCompilers["before-native"].lean_identity,observedCompilers["after-native"].lean_identity',"Same complete compiler identity epoch");
 for(const q of ["critical-ancestry3-foundation-validation-v1","critical-ancestry3-scoped-acceptance-v1","critical-ancestry3-attempt-v1","ANCESTRY3_THREE_MODULES_SIX_FULL_ENDPOINTS27_ACCEPTED","FAILED_NO_FULL_ANCESTRY3_ACCEPTANCE"]){has(native,q,"Literal native schema/status "+q);has(code,q,"Matching reader schema/status "+q);}
 for(const q of ["current_copy_receipt_record","parent_context_epoch","parent_object_epoch","initial_context_records","final_context_records","fresh_modules","current_stage_records","native_costs","native_group_caps","prior_native_costs"]){has(native,'"'+q+'"',"Actual native constructor "+q);has(code,q,"Exact reader constructor join "+q);}
 has(code,'keys(baseEpoch,Object.keys(scope.foundation_context)',"Complete current Foundation pair epoch");
 has(code,'same(parent.initial_context_records,initial',"Initial1/8 exact original epoch");
 has(code,'same(r.context_before,epoch',"Sequential complete epochs");
 has(code,'require(!own(epoch,path)',"Compile cannot overwrite accepted object");
 has(code,'same(r.context_after,epoch',"Same object epoch through replay/audit");
 has(code,'same(r.direct_dependency_objects[dep],r.context_before[dep.replace',"Actual direct dependency epoch");
 has(code,'Object.keys(finalEpoch).length===11',"Full final11 paths");has(code,'Object.keys(finalEpoch).filter(p=>p.endsWith(".olean")).length===4',"Full final4 objects");
 has(code,'same(fresh.full_statements,row.full_statements',"Acceptance keeps complete caller statements");
 has(code,'same(fresh.source_observed_axioms,stages[',"Source printed axiom observations joined");
 has(code,'same(fresh.observed_axioms,stages[auditName].observed_axioms',"Imported full audit axiom observations joined");
 has(code,'OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION',"Partial original output grants no admission");
 has(code,'full_component_admission:false',"Failure branch has no new credit");
 has(code,'MATCHED_CRITICAL_ANCESTRY3_COMPONENT_ORIGINALS_PENDING_ROOT_HOST_ADMISSION',"Matched native still needs genuine outer admission");
 has(code,'full_host_or_archive_admission:false',"Native matching never admits outer custody");
 has(code,'attempt.raw_export_errors.length===0',"Success requires complete clean raw export");
 has(code,'canonical_ledger_entries_added:0',"No canonical ledger credit");
 for(const r of inv.literal_reuses)auth(r.source,"Complete literal helper "+r.path);
 const dec=inv.literal_reuses.find(r=>r.path.endsWith("/DecodeNativeRaw.js")).source,util=inv.literal_reuses.find(r=>r.path.endsWith("/RawDataBytes.js")).source;
 need(norm(dec.record).computed_git_blob==="f0b23dd08e96aaad9b3dd705396340ac211bfee1","Literal native decoder f0b");
 need(norm(util.record).computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa","Literal raw-byte utility1d78");
 need(contract.native_raw.generic_decoder_per_file_recovery_cap===8388608&&contract.native_raw.recovery_bound_not_silently_enlarged===true,"No enlarged existing decoder recovery cap");
 for(const[k,v]of Object.entries(contract.operations))need(v===0,"No contract execution "+k);
 for(const[k,v]of Object.entries(contract.current))need(v===null,"No current contract observation "+k);
 return {schema:"p196-critical-ancestry3-native-actual-controls-source-review-v1",status:"PASS_SOURCE_ONLY_NATIVE_ACTUAL_READER_UNINVOKED",
 check_count:checks.length,checks,selected:Object.fromEntries(Object.entries(selected).map(([k,w])=>[k,norm(w.record)])),
 construction_inverse:norm(input.inverse.record),construction_counts:inv.counts,ownership_amendment:norm(input.owner_amendment.record),ownership_counts:owner.counts,combined_source_positions:32,
 native_source_pool_bodies:49,current_NULL_externals:22,native_scope:{modules:3,endpoints:6,arguments:27,native_stages:9,native_originals:67,separate_originals:2,compiler_observations:2,parent_objects:1,parent_files:2,initial_files:8,final_objects:4,final_files:11},
 full_argument_arities:[6,6,5,5,0,5],native_group_caps:scope.native_group_caps,prior_native_costs:scope.prior_native_costs,
 actual_verifier_invocations:0,decoder_invocations:0,synthetic_fixture_invocations:0,old_source_gate_reruns:0,old_native_or_mathematical_suite_reruns:0,provider_requests:0,original_LOG_requests:0,archive_requests:0,native_processes:0,ref_mutations:0,
 qualification:"Pure source and exact-data comparison. Function construction checked syntax only. No current native originals, copied Foundation receipt, execution, object, or acceptance was invented. Complete binary payload inspection remains outside this native reader."};
}
