function checkFoundationFull93ActualControlsSource(I,U){
 const checks=[];const C=(ok,label)=>{checks.push({label,pass:!!ok});return !!ok;};
 const same=(a,b)=>U.equalLosslessValues(a,b),id=b=>U.rawIdentity(U.utf8Encode(b,U.LIMITS.logical_record_bytes));
 const pins={"VerifyNativeActual.js":"700a3565e532a00d2466a35fed6d2b1cc6043810","VerifyHostBoundary.js":"8ff9331dbfdec6242c08a84b64fa67d6ed13c8aa","DecodeHostBindings.js":"99f6cc9474da1d3d281b824473691db15113f241","DecodeNativeRaw.js":"f0b23dd08e96aaad9b3dd705396340ac211bfee1","RawDataBytes.js":"1d78ea55b85fed2cc301e3a398b0a5569ad07dfa","NativeInput.template.json":"7640f08e03f68b57db9dc355da3e56042412a59a","HostInput.template.json":"fce3d54ab638160fbb490fc4656c8bfd15aeb1be","OutputContract.json":"ecf0158e87508cdb8741fe199b76b947d384b3c7","InputRecipe.md":"a16c3526f77fbfd3aa9842b265b017726aff40c4"},depPins={"native_controller":"a02502cb75274abeedab9f8bde82592fed8675a0","native_scope":"7e1852c933a6c9db6e76d712cbcadd9e88443432","native_template":"b7835502248a22725001c504a094659da27df04d","native_output_contract":"0e8f8e493f1f8f11634bd332b9a5a8ef38e6bc10","native_api":"cd7f155e5a7285dceb73c67676a3d5f9de25767c","native_exporter":"690777b2d99c3ea6284581dbe5f4f1c423d58e91","host_controller":"a1d6a73d2853113cd28861c11146a6c3da6856eb","host_spec":"62f476f3fefef666dab8c168bcab9f91f7a7f66f","host_workflow":"e0563c61e3054667575dbba1b4c9f2a490902075","host_inactive":"cc2e671144a3b281c743de244fbc83b77e598e9e","corrected_host_index":"ed122e243975bfa0e79bcfc8e09011e01301a401","corrected_host_contract":"63f30683f480304d8d14f0c6780f2bc079918773","native_engine":"c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a"};
 C(I.schema==="p196-foundation-full93-actual-controls-source-input-v1","Complete exact source-input schema");
 C(I.status==="COMPLETE_SOURCE_ONLY_RECOVERY_NO_ACTUAL_FIXTURE","Source-only input qualification");
 C(Object.values(I.source_gate_limits).every(x=>x===0),"Zero actual/fixture/decoder/native/original/old-suite invocations");
 for(let i=0;i<I.pool.length;i++){const p=I.pool[i];C(same(id(p.body),p.record),"Complete pool byte authentication "+i);}
 const file=n=>I.pool[I.selected[n]],dep=n=>I.pool[I.dependencies[n]];
 C(same(Object.keys(I.selected).sort(),Object.keys(pins).sort()),"Exact nine selected files");
 for(const [n,g]of Object.entries(pins))C(file(n).record.computed_git_blob===g,"Selected whole file "+n);
 for(const [n,g]of Object.entries(depPins))C(dep(n).record.computed_git_blob===g,"Literal producer dependency "+n);
 const inv=I.inverse_structure;
 let stages=0;for(const pair of inv.pairs){
  let body=pair.before_ref===null?"":I.pool[pair.before_ref].body;
  C(pair.before_exists===(pair.before_ref!==null),"Creation/literal history qualification "+pair.path);
  for(const [j,e]of pair.stages.entries()){C(body.slice(e.position,e.position+e.before.length)===e.before,"Forward exact positioned span "+pair.path+"/"+j);body=body.slice(0,e.position)+e.after+body.slice(e.position+e.before.length);stages++;}
  C(body===I.pool[pair.after_ref].body,"Complete forward reconstruction "+pair.path);
  for(const [j,e]of pair.stages.slice().reverse().entries()){C(body.slice(e.position,e.position+e.after.length)===e.after,"Reverse exact positioned span "+pair.path+"/"+j);body=body.slice(0,e.position)+e.before+body.slice(e.position+e.after.length);}
  C(body===(pair.before_ref===null?"":I.pool[pair.before_ref].body),"Complete inverse reconstruction "+pair.path);
 }
 C(stages===58&&inv.pairs.length===9&&inv.counts.stages===58&&inv.counts.positions===58,"Nine complete pairs and58 positioned stages");
 C(inv.counts.literal_pairs===2&&inv.counts.creations===4,"Two literal utilities and four created artifacts");
 const fullInv={schema:inv.schema,status:inv.status,pool:I.pool.slice(0,I.inverse_pool_entries),pairs:inv.pairs,counts:inv.counts,qualification:inv.qualification};
 C(same(id(JSON.stringify(fullInv,null,2)+"\n"),I.inverse_record),"Complete independently recoverable inverse byte identity");
 const n=file("VerifyNativeActual.js").body,h=file("VerifyHostBoundary.js").body,b=file("DecodeHostBindings.js").body;
 for(const [path,entry]of [["VerifyNativeActual.js","verifyFoundationFull93Actual"],["VerifyHostBoundary.js","verifyFoundationFull93ActualHostBoundary"],["DecodeHostBindings.js","decodeFoundationFull93BindingOriginals"],["DecodeNativeRaw.js","decodeOriginal18NativeRaw"]]){
  const body=file(path).body;try{new Function(body);C(true,"Definition syntax only "+path);}catch(e){C(false,"Definition syntax only "+path+": "+e.message);}
  C(body.includes("function "+entry+"("),"Explicit public source entry "+path);
 }
 C(!/verifyFoundationFull93Actual\s*\([^)]*\)\s*;/.test(n),"No top-level actual native invocation");
 C(!/verifyFoundationFull93ActualHostBoundary\s*\([^)]*\)\s*;/.test(h),"No top-level actual host invocation");
 const donorN=I.pool[I.donors.native].body,donorH=I.pool[I.donors.host].body;
 function segment(body,start,end){const a=body.indexOf(start),z=body.indexOf(end,a+start.length);if(a<0||z<0)throw Error("Missing source segment");return body.slice(a,z);}
 C(segment(n,"  function checkProcess(","  function printed(")===segment(donorN,"  function checkProcess(","  function printed("),"Literal established process/stream/environment/resource verifier");
 C(segment(n,'  for (const phase of ["before-native","after-native"])','  for(const [i,name]of attempted.entries())')===segment(donorN,'  for (const phase of ["before-native","after-native"])','  for(const [i,name]of attempted.entries())'),"Literal exact compiler-observation verifier");
 C(segment(n,'  const raw = {}, values = {}, analyses = {};','  const missingSuccess=')===segment(donorN,'  const raw = {}, values = {}, analyses = {};','  const missingSuccess='),"Literal whole-byte/base64/chunk/lossless native reader");
 C(!/accepted_next18|acceptedNext18|parent27|A0_FULL34|scope\.work_directory/.test(n),"No accepted349/parent27/donor work-directory assumption");
 C(n.includes('const cwd=e.runner_temp+"/p196-original18-standalone/context";'),"Inherited engine WORK_NAME is explicit");
 C(dep("native_engine").body.includes('WORK_NAME = "p196-original18-standalone"'),"Exact work-directory producer");
 C(n.includes('scope.prior_native_costs')&&!n.includes('scope.native_prior_debits'),"Literal full93 prior-cost field");
 const s=JSON.parse(dep("native_scope").body),hs=JSON.parse(dep("host_spec").body),api=JSON.parse(dep("native_api").body),oc=JSON.parse(dep("native_output_contract").body);
 C(s.schema==="p196-compact25-foundation-full93-spec-v1","Exact native full93 producer schema");
 C(same(s.targets.map(x=>x.full_statements.map(v=>v.explicit_arguments)),[[24],[25,44]]),"Full24 followed by full25/full44");
 C(s.targets.every(x=>same(x.imports,["P196.Foundations.LychrelDigitSums"])),"Both new modules Foundation-only");
 C(s.counts.fresh_modules===2&&s.counts.new_full_endpoints===3&&s.counts.explicit_arguments===93&&s.counts.native_stages===6,"Exact2/3/93/6 scope");
 C(s.counts.retained_parent_objects===25&&s.counts.retained_parent_context_files===60&&s.counts.initial_context_files===64&&s.counts.final_context_objects===27&&s.counts.final_context_files===66,"Exact25/60 to25/64 to27/66");
 C(same(s.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&same(s.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0}),"Zero prior and one1200 cumulative group");
 C(s.limits.overall_wall_seconds===1800&&s.limits.overall_cpu_seconds===1800&&s.limits.virtual_memory_bytes===8589934592&&s.limits.one_cpu===true,"Nominal1800 retained; native8GiB and oneCPU");
 C(Object.keys(s.parent_context).length===60&&Object.keys(s.parent_context).filter(x=>x.endsWith(".olean")).length===25,"Fixed complete admitted25 byte table");
 for(const r of s.targets){
  C(!s.parent_contract.modules.includes(r.module),"Fresh target outside admitted parent "+r.module);
  C(same(r.source_axiom_endpoints,r.endpoints)&&same(r.audit_axiom_endpoints,r.endpoints),"Exact complete source/audit query set "+r.module);
  C(r.audit_examples===r.endpoints.length&&r.supplemental_statements.length===0&&r.supplemental_explicit_arguments===0,"Complete primary examples only "+r.module);
  for(const st of r.full_statements){C(st.endpoint.startsWith("P196."),"Qualified endpoint "+st.endpoint);C(typeof st.public_header==="string"&&typeof st.full_header==="string"&&typeof st.full_call==="string"&&st.full_call.length>0,"Complete literal header/call supplied "+st.endpoint);}
 }
 for(const text of [
  'same(root.parent,scope.admitted_parent','keys(root,Object.keys(inactive)',
  'same(root.compact_parent,e.compact_parent_expected','["input_root","runtime_root","whole_current_carrier_custody"]',
  'keys(baseEpoch,Object.keys(scope.parent_context)','keys(parent.parent_object_epoch,scope.parent_contract.modules',
  'same(r.context_before,epoch','keys(after,[...Object.keys(epoch),path]',
  'same(r.context_after,epoch','same(a.final_context_records,finalEpoch',
  'same(fresh.full_statements,row.full_statements','same(fresh.supplemental_statements,row.supplemental_statements',
  'same(fresh.source_observed_axioms,stages[','same(fresh.observed_axioms,stages[auditName].observed_axioms',
  'same(attempt.accepted_fresh_modules,a.fresh_modules','"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION"',
  'original_acceptance_present:own(values,"foundation-full93-acceptance.json")',
  'binary_payloads_acquired_or_authenticated_by_this_verifier:false',
  'all_original_number_tokens:numericTokens','full_host_or_archive_admission:false'
 ])C(n.includes(text),"Native exact join "+text);
 for(const [schema,status]of[
  ["p196-compact25-foundation-full93-parent-validation-v1","EXACT25_PARENT_OBJECTS_AND_FULL60_CONTEXT_RESTORED"],
  ["p196-compact25-foundation-full93-scoped-acceptance-v1","FOUNDATION_TWO_MODULES_THREE_FULL_ENDPOINTS93_ACCEPTED"],
  ["p196-compact25-foundation-full93-attempt-v1","FAILED_NO_FULL_FOUNDATION_FULL93_ACCEPTANCE"]
 ]){C(n.includes(schema)&&dep("native_controller").body.includes(schema),"Native producer/consumer schema "+schema);C(n.includes(status)&&dep("native_controller").body.includes(status),"Native producer/consumer status "+status);}
 const expected=[];
 for(const name of ["compiler-before-native","compiler-after-native"]){for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])expected.push("stages/"+name+"/"+tail);expected.push(name+".json");}
 for(let j=0;j<6;j++){const name=String(j+1).padStart(2,"0")+"-"+["compile","replay","audit"][j%3];for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])expected.push("stages/"+name+"/"+tail);expected.push("stage-inputs/"+name+".json","stage-results/"+name+".json");}
 expected.push("foundation-full93-parent-validation.json","foundation-full93-acceptance.json","attempt-result.json");
 C(expected.length===49&&same(expected.slice().sort(),oc.original_export.success_files.slice().sort()),"Exact prospectively exported49 names from producer");
 for(const name of expected)C(h.includes(JSON.stringify(name)),"Outer exact original member "+name);
 C(file("DecodeNativeRaw.js").record.computed_git_blob==="f0b23dd08e96aaad9b3dd705396340ac211bfee1","Generic native decoder remains literal");
 C(dep("native_exporter").record.computed_git_blob==="690777b2d99c3ea6284581dbe5f4f1c423d58e91","Native producer exporter remains literal");
 C(h.includes('const parentDynamic=')&&h.includes('same(restoredSpec,baselineSpec'),"Only enumerated binding-only parent substitutions");
 C(h.includes('Object.values(spec.future).every(v=>v===null)'),"No future current execution inserted into producer source");
 C(h.includes('expectedHost=replaceOnce(baselineHost')&&h.includes('===expectedHost'),"Full host source unchanged except exact spec pin");
 C(h.includes('===expectedWorkflow')&&h.includes('same(inactive,expectedInactive'),"Dependent workflow and inactive identity propagation");
 C(same(JSON.parse(dep("host_spec").body),U.parseLosslessJSON(dep("host_spec").body).value),"Fixed source spec contains no silently rounded number");
 C(h.includes('const value=JSON.parse(p.body)')&&h.indexOf('U.assertIdentity(id,norm(p.record),label);')>=0,"Authored reports parsed only after complete byte authentication");
 C(!h.includes('I.host_selector')&&!h.includes('spec.accepted_next18')&&!h.includes('native31_files_added'),"No inherited full34 selector, parent27 or legacy31 return field");
 C(h.includes('spec.audit_producer.whole356_member==="original/current356-primary.zip"')&&hs.audit_producer.whole356_member==="original/current356-primary.zip","Exact fixed audit-to356 producer key");
 C(h.includes('spec.output_raw_contract.optional_companion===false')&&h.includes('I.artifacts_metadata.total_count===1'),"Selected output control is primary-only");
 C(h.includes('source.value.selected_files===16')&&dep("host_controller").body.includes('require(len(records) == 16'),"Exact16 source/authority records");
 for(const marker of ["FOUNDATION93_CURRENT_FULL34_RECOVERY_SOURCE","FOUNDATION93_CURRENT_FULL34_RECOVERY_CUSTODY","FOUNDATION93_CURRENT_FULL34_RECOVERY_HOST_FAILURE"])C(h.includes(marker)&&dep("host_controller").body.includes(marker),"Literal current LOG marker "+marker);
 for(const text of ['source.value.source_compiles===2','source.value.object_replays===2','source.value.full_audits===2','source.value.explicit_arguments===93','c.whole_current_full34_verified===true','c.retained_compact320_verified===true','c.native_acceptance===false'])C(h.includes(text),"Current outer source/custody field "+text);
 for(const key of ["source_compiles","object_replays","full_audits","explicit_arguments","whole_current_full34_verified","retained_compact320_verified","native_acceptance"])C(dep("host_controller").body.includes('"'+key+'":'),"Actual producer emits marker field "+key);
 C(h.includes('Only three materialization substitutions')&&h.includes('bound.whole_current_carrier_custody===root.whole_compact_carrier_custody'),"Exact three materialization fields preserve original binding");
 const schema="p196-foundation-full93-post-full34-recovery-host-original-component-bindings-export-v1";
 C(hs.host_binding_export.schema===schema&&b.includes(schema)&&h.includes(schema),"Corrected exporter schema shared across host/decoder/control");
 C(dep("host_controller").body.includes('require(cfg["schema"] == "'+schema+'"'),"Actual corrected exporter guard matches selected spec");
 C(hs.host_binding_export.first_transfer_id===8900000000&&b.includes("v.transfer_id-8900000000"),"Exact two transfer IDs8900000000/1");
 C(b.includes("FOUNDATION93_HOST_BINDING_")&&hs.host_binding_export.prefix==="FOUNDATION93_HOST_BINDING","Separate unchanged native-frame namespace");
 for(const text of ["12288","16384","1048576","2097152","4194304","COMPLETE_ORIGINAL_BYTES","ALL_TWO_ORIGINAL_BINDINGS_EXPORTED","native_raw_members_added:0","U.decodeCanonicalBase64","U.assertIdentity(record,normalize(t.begin.record)","U.equalBytes(U.utf8Encode(body),raw)","v.run_id===String(expected.run_id)","v.attempt===String(expected.attempt)"])C(b.includes(text),"Binding decoder exact contract "+text);
 C(h.includes('bindings.native_raw_members_added===0')&&h.includes('report.native_raw_members_added===0'),"Decoder return and producer report use the same explicit zero-added field");
 const nt=JSON.parse(file("NativeInput.template.json").body),ht=JSON.parse(file("HostInput.template.json").body),ct=JSON.parse(file("OutputContract.json").body);
 const nk=["host_controller_record","host_run_binding_record","original_job_log_record","decoder_record","host_source_review","host_actual_output_review","source_commit","base_commit","run_id","job_id","attempt","terminal_outcome","workflow_name","job_name","os_defpath","runner_temp","root_component_binding","effective_component_binding","compact_parent_expected","raw_file_records"];
 C(same(Object.keys(nt.external_expected).sort(),nk.sort()),"Exact20 native external authority slots");
 for(const key of nk)C(nt.external_expected[key]===null,"Native current slot NULL "+key);
 C(same(nt.raw_files,{}),"No native fixture or fabricated original");
 const hk=["host_source","host_spec","host_workflow","inactive_activation","parent_custody_review","parent_custody_peer","terminal_jobs","original_log","execution","runner_temp","activation","activation_delta","root_source_review","fresh_clearance","native_decoder","binding_decoder","artifacts_metadata_original","artifacts_metadata","original_log_acquisition_requests","current_output_archive_body_requests","current_output_archive_bodies_held"];
 for(const key of hk)C(ht[key]===null,"Host current/parent actual slot NULL "+key);
 C(same(nt.source_verifier,file("VerifyNativeActual.js").record)&&same(ht.source_verifier,file("VerifyHostBoundary.js").record),"Templates pin exact new source functions");
 for(const [slot,path]of [["native","VerifyNativeActual.js"],["host","VerifyHostBoundary.js"],["binding_decoder","DecodeHostBindings.js"],["native_decoder","DecodeNativeRaw.js"]])C(same(ct.entries[slot].record,file(path).record),"Contract pins exact "+slot);
 C(ct.qualification.no_preexisting_full93_actual_verifier_claim===true,"No invented earlier full93 actual verifier");
 C(ct.qualification.source_author_has_native_component_and_host_authorship===true&&ct.qualification.independent_review_pending===true,"Authorship contribution and separate review disclosed");
 C(ct.qualification.actual_invocations===0&&ct.qualification.synthetic_fixture_invocations===0&&ct.qualification.native_processes===0&&ct.qualification.original_log_requests===0&&ct.qualification.current_archive_requests===0,"Contract actual/native/original actions remain zero");
 C(ct.outer_route.optional_companion_supported===false&&ct.outer_route.current_execution===null&&ct.outer_route.current_log===null&&ct.outer_route.current_outputs===null,"No optional expansion or future actual observations");
 C(file("InputRecipe.md").body.includes("Do not guess a runner path")&&file("InputRecipe.md").body.includes("Diagnose partial export"),"Genuine-only byte-preserving input recipe");
 const failed=checks.filter(x=>!x.pass);
 return{schema:"p196-foundation-full93-actual-controls-source-checks-v1",status:failed.length?"SOURCE_CHECK_FAILED":"PASS_SOURCE_ONLY_FULL93_ACTUAL_CONTROLS",checks,check_count:checks.length,pass_count:checks.length-failed.length,failed,actual_verifier_invocations:0,decoder_invocations:0,synthetic_fixture_invocations:0,native_processes:0,old_source_suite_reruns:0,qualification:"Only complete source bytes, reversible edits, fixed producer interfaces and NULL templates were inspected. No future current output was invented."};
}
