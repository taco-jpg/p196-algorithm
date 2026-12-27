"use strict";
/* Static source/byte integration checks only. Never call the native actual reader,
   a LOG decoder, historical checker, native process or synthetic receipt fixture. */
function checkUniformCenterFull12ActualControlsSource(input,U){
 const checks=[];
 function need(ok,name,detail){if(!ok)throw Error(name+(detail?" | "+String(detail):""));checks.push({name,status:"PASS"});}
 function norm(r){return {bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256};}
 function can(v){if(Array.isArray(v))return "["+v.map(can).join(",")+"]";if(v!==null&&typeof v==="object")return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+can(v[k])).join(",")+"}";return JSON.stringify(v);}
 const eq=(a,b)=>can(a)===can(b);
 const id=body=>norm(U.rawIdentity(U.utf8Encode(body,33554432)));
 function read(w,name,pin){need(w&&typeof w.body==="string"&&w.record,name+":whole body");need(eq(id(w.body),norm(w.record)),name+":exact bytes/SHA/Git");if(pin)need(norm(w.record).computed_git_blob===pin,name+":frozen pin");return w.body;}
 function json(w,name,pin){return JSON.parse(read(w,name,pin));}
 function segment(body,start,end){const a=body.indexOf(start),b=body.indexOf(end,a+start.length);need(a>=0&&b>a,"complete source segment "+start);return body.slice(a,b);}
 need(input.schema==="p196-uniform-center-full12-actual-controls-source-input-v1","source input schema");
 read(input.utility,"byte utility","1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
 const donorIndex=json(input.donor_index,"frozen critical67 donor index","272a3c112edd8e4cda097689a0d3a69880b81a32");
 const inverse=json(input.full_inverse,"full source inverse","f038a69477de46131042171c6a20334b6e2f1ad5");
 const producerIndex=json(input.producer_index,"uniform producer index","40da2f84b29d6d323f45ded94a7ea54bdf821f55");
 const producerInput=json(input.producer_source_input,"complete uniform native source input","4d4570150cff6c39e8e4c2f747ace89bf41b8fad");
 const producerOutput=json(input.producer_output_contract,"literal uniform producer output contract","8c71f2688146e1a75e812e9b6e8a9158b5643fd0");
 json(input.producer_api,"literal uniform API","1a7814e5cda9b9a9e4949de3bb2183da867c89dc");
 const peerIndex=json(input.producer_peer_index,"existing source788 index","233ee7c1b5be5b7eba5336c627229917fb09f958");
 json(input.producer_peer_review,"existing source788 review","4157eec304333dc16a431a9cc33a514c9448cbde");
 const decoder=read(input.generic_decoder,"literal generic native decoder","f0b23dd08e96aaad9b3dd705396340ac211bfee1");
 need(decoder.includes("decodeOriginal18NativeRaw"),"generic decoder public entry retained");
 const producerPool={};
 for(const w of Object.values(producerInput.complete_inverse.pool)){
  read(w,"whole producer source "+norm(w.record).computed_git_blob);producerPool[norm(w.record).computed_git_blob]=w;
 }
 for(const p of producerInput.correction_inverse.pairs)for(const key of ["before","after"]){
  const w=p[key];if(typeof w.body==="string"){read(w,"narrow producer correction "+key);producerPool[norm(w.record).computed_git_blob]=w;}
 }
 const selectedNative={
  controller:"8661f05a7e99acbb2527c4f816bd463d3dbceff1",
  scope:"75aadd47e1d36f5d790c9f450d8b5be10318a68a",
  inactive:"ad4b9f4b5e57f791f56bca73e2455c25ed5b5668"
 };
 for(const [k,pin]of Object.entries(selectedNative)){
  need(producerPool[pin]&&norm(producerIndex.selected[k]).computed_git_blob===pin,"exact final selected native "+k);
  need(norm(peerIndex.selected[k]).computed_git_blob===pin,"existing peer selects same native "+k);
 }
 const native=producerPool[selectedNative.controller].body,scope=JSON.parse(producerPool[selectedNative.scope].body),inactive=JSON.parse(producerPool[selectedNative.inactive].body);
 need(scope.schema==="p196-uniform-center-full12-strict-foundation-spec-v1"&&scope.targets.length===1,"sole uniform native target");
 const target=scope.targets[0];
 need(target.module==="P196.Direct196Nongrowth.GroupThreeCenteredFutureProfile","exact uniform module");
 need(norm(target.source).computed_git_blob==="4a2326e2e4e784e724c4b5688ea2e4adccf5381d"&&norm(target.audit).computed_git_blob==="1b7359bcc99fff345b52769e8be652fa9a78ce39","literal source/audit pins");
 const source=producerPool[norm(target.source).computed_git_blob].body,audit=producerPool[norm(target.audit).computed_git_blob].body;
 need(source.includes(target.full_statements[0].public_header),"whole selected public full12 header in source");
 need(audit.includes(target.full_statements[0].full_block),"whole selected full12 call in audit");
 need(eq(target.full_statements.map(x=>x.explicit_arguments),[12]),"one complete full12 interface");
 need(eq(target.full_statements[0].argument_names,["f","cut","hf","hCut","h0","h1","h2","h3","h4","h5","hNine","hCenter"]),"literal full12 argument order");
 need(eq(target.source_axiom_endpoints,[])&&eq(target.source_print_names,[])&&target.source_axiom_query_status==="NOT_QUERIED","frozen source query policy");
 need([...source.matchAll(/^#print axioms (\S+)$/gm)].length===0,"selected source emits no axiom query");
 need(eq([...audit.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),target.audit_axiom_endpoints),"imported audit queries exactly its complete endpoint");
 need(eq(target.audit_axiom_endpoints,target.endpoints)&&target.endpoints.length===1,"sole qualified audit endpoint");
 need(eq(target.audit_example_arities,[12])&&target.audit_examples===1,"exact imported full12 arity");
 need(eq(target.imports,["P196.Foundations.LychrelDigitSums"]),"Foundation-only module import");
 need(scope.counts.retained_parent_objects===1&&scope.counts.retained_parent_context_files===2&&scope.counts.initial_context_objects===1&&scope.counts.initial_context_files===4&&scope.counts.final_context_objects===2&&scope.counts.final_context_files===5,"strict context1/2 to1/4 to2/5");
 need(scope.counts.fresh_modules===1&&scope.counts.new_full_endpoints===1&&scope.counts.explicit_arguments===12&&scope.counts.native_stages===3,"one module/one endpoint/full12/three stages");
 need(eq(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&eq(scope.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0}),"literal1200/prior0 group");
 need(scope.limits.virtual_memory_bytes===8589934592&&scope.limits.per_audit_wall_seconds===60&&scope.limits.cleanup_wall_seconds===3&&scope.limits.one_cpu===true&&scope.limits.threads===1,"finite8GiB oneCPU audit60 cleanup3");
 need(scope.limits.overall_wall_seconds===1800&&scope.limits.overall_cpu_seconds===1800,"nominal1800 fields remain literal");
 const sourceAuthority=target.source_authority;
 const originalPacket=json(producerPool[norm(sourceAuthority.original_packet).computed_git_blob],"original full12 source packet","1e94fc2f6e197504d6a617019b5cfb17d7df0851");
 const importPacket=json(producerPool[norm(sourceAuthority.import_successor_packet).computed_git_blob],"import successor source packet","760f98d7602888cb609d67c9005002f80dce507e");
 need(originalPacket.arguments===12&&eq(importPacket.arguments,[12]),"historical scalar12 versus explicit successor[12] preserved");
 need(native.includes('import_packet["arguments"] == [12]'),"final native authority uses exact successor argument-array shape");
 need(native.includes('source_observed_axioms": None')&&native.includes('"source_print_observations": observations["compile"]')&&native.includes('"dependency_observation_origin": "IMPORTED_FULL12_AUDIT_AFTER_SAME_OBJECT_KERNEL_REPLAY"'),"actual producer separates absent source query and full-audit observations");
 need(native.includes('observations["compile"] == {}')&&native.includes('self.stage(number, kind, row, "NEW_SOURCE")'),"producer same triple and empty PRINT observation guard");
 need(native.includes('for kind in ("compile", "replay", "audit"):'),"producer mandates kernel replay before full audit");
 need(inverse.pairs.length===4&&Object.keys(inverse.pool).length===8,"four whole before/after pairs");
 const selectedPins={verifier:"2acd352e158e38a605e9d9d97e6cc0457a6c0b06",template:"b5bb09c6a626b246180e49a92b8369c1c1fcff19",contract:"306500aa46c5feb099d20c217e83b653fae92bb7",recipe:"9117dd38cef86bf1b96c7a6b2dc400e60a7e9f31"};
 const beforePins={verifier:"66bcbd42ae96d944edc79f02e3f726e00729099d",template:"777427411ddad6039cc3fd50e9f43d673c9bc80a",contract:"f764f2bf14df279111af8bf1f0caf12195ea2a2a",recipe:"f77d2e0f7f4e278b705c7845632fa71f6b80a42d"};
 for(const [pin,w]of Object.entries(inverse.pool))read(w,"whole actual-controls pool "+pin,pin);
 const old={},now={};let totalStages=0,totalPositions=0;
 for(const p of inverse.pairs){
  need(!now[p.role]&&selectedPins[p.role],"unique current source role "+p.role);
  const b=inverse.pool[p.before.body_ref],a=inverse.pool[p.after.body_ref];
  need(b&&a&&eq(b.record,p.before.record)&&eq(a.record,p.after.record),"complete pair references "+p.role);
  need(b.record.computed_git_blob===beforePins[p.role]&&a.record.computed_git_blob===selectedPins[p.role],"frozen before/after pair "+p.role);
  need(eq(a.record,input.selected[p.role]),"selected current source "+p.role);
  const historicPath=donorIndex.publication_rows.find(r=>norm(r.record).computed_git_blob===beforePins[p.role]);
  need(historicPath&&p.before_path===historicPath.path,"exact historical donor publication path "+p.role);
  old[p.role]=b;now[p.role]=a;
  let text=b.body,currentId=id(text);
  for(const stage of p.stages){
   totalStages++;need(eq(currentId,stage.before_record),"forward stage predecessor "+p.role+"/"+totalStages);
   for(const q of stage.positions){
    totalPositions++;need(text.slice(q.offset_utf16,q.offset_utf16+q.before.length)===q.before,"whole removed span "+p.role+"/"+totalPositions);
    need(U.utf8Encode(text.slice(0,q.offset_utf16),33554432).length===q.offset_utf8,"exact byte coordinate "+p.role+"/"+totalPositions);
    text=text.slice(0,q.offset_utf16)+q.after+text.slice(q.offset_utf16+q.before.length);
   }
   currentId=id(text);need(eq(currentId,stage.after_record),"forward stage successor "+p.role+"/"+totalStages);
  }
  need(text===a.body,"complete forward result "+p.role);
  for(const stage of [...p.stages].reverse())for(const q of [...stage.positions].reverse()){
   need(text.slice(q.offset_utf16,q.offset_utf16+q.after.length)===q.after,"exact inverse span "+p.role);
   text=text.slice(0,q.offset_utf16)+q.before+text.slice(q.offset_utf16+q.after.length);
  }
  need(text===b.body,"complete inverse result "+p.role);
 }
 need(totalStages===155&&totalPositions===171&&inverse.counts.stages===155&&inverse.counts.positions===171,"complete155-stage171-position delta");
 const actual=now.verifier.body,template=JSON.parse(now.template.body),oldTemplate=JSON.parse(old.template.body),contract=JSON.parse(now.contract.body),recipe=now.recipe.body;
 need(typeof new Function(actual)==="function","selected actual reader syntax constructs without invocation");
 need(actual.includes("function verifyUniformCenterFull12Actual(input, U)"),"selected public actual entry");
 need(actual.includes('input.schema === "p196-uniform-center-full12-actual-input-v1"'),"uniform actual input schema");
 need(!actual.includes("verifyCriticalAncestry3Actual"),"no stale actual reader entry");
 const ancestryLines=actual.split("\n").filter(l=>/ancestry3|Ancestry3|ANCESTRY3/.test(l));
 need(ancestryLines.length===1&&ancestryLines[0].includes("p196-root179-critical-ancestry3-foundation-authority-v1"),"only historical Foundation schema keeps ancestry name");
 need(eq(template.fixed_scope.record,norm(producerPool[selectedNative.scope].record))&&template.fixed_scope.body===producerPool[selectedNative.scope].body,"template exact selected scope");
 need(eq(template.fixed_binding_template.record,norm(producerPool[selectedNative.inactive].record))&&template.fixed_binding_template.body===producerPool[selectedNative.inactive].body,"template exact selected inactive binding");
 for(const key of ["fixed_foundation_authority","fixed_admitted25_root","fixed_admitted25_peer"])need(eq(template[key],oldTemplate[key]),"literal inherited whole historical authority "+key);
 need(norm(template.fixed_foundation_authority.record).computed_git_blob==="13e2d761d4eebec5942198e0fe67983e635ff06e","exact old Foundation authority pin");
 need(JSON.parse(template.fixed_foundation_authority.body).schema==="p196-root179-critical-ancestry3-foundation-authority-v1","historical Foundation authority schema not relabeled");
 need(template.source_entry==="verifyUniformCenterFull12Actual"&&eq(template.source_verifier,now.verifier.record),"template current entry/pin");
 need(Object.keys(template.external_expected).length===22&&Object.values(template.external_expected).every(v=>v===null),"exact22 NULL external fields");
 need(eq(Object.keys(template.external_expected),Object.keys(oldTemplate.external_expected)),"existing22 external roles unchanged");
 need(eq(template.raw_files,{})&&template.qualification.native_original_count===31,"no current native fixture and31 expected members");
 need(template.qualification.source_observed_axioms===null&&template.qualification.source_axiom_query_status==="NOT_QUERIED"&&template.qualification.compile_observed_axioms_describe_prints_only===true,"template records absent query without invented dependency set");
 need(template.qualification.outer_host_and_binding_decoder_source_unbound===true,"future uniform outer host remains unbound");
 need(actual.includes('binding.schema==="p196-uniform-center-full12-run-binding-v1"')&&actual.includes('"ROOT_BOUND_EXACT_FOUNDATION_COPY_FOR_UNIFORM_CENTER_FULL12"')&&actual.includes('"COPY_ONE_FOUNDATION_BUILD_UNIFORM_CENTER_FULL12"'),"exact uniform active native binding protocol");
 need(actual.includes('copy.schema==="p196-uniform-center-full12-foundation-copy-v1"'),"exact uniform copied-Foundation schema");
 for(const [field,pin]of Object.entries(selectedNative))need(actual.includes(pin),"reader pins selected native "+field);
 need(actual.includes('same(row.source_axiom_endpoints,[]')&&actual.includes('same(row.source_print_names,[]'),"source query/print names explicitly empty");
 need(actual.includes('same(row.audit_axiom_endpoints,row.endpoints'),"full audit selects complete endpoint");
 const printed=segment(actual,"  function printed(name,row) {","  const checkUniformAcceptedQuery=");
 need(printed.includes('const expected=kind==="compile"?row.source_axiom_endpoints:row.audit_axiom_endpoints;'),"phase-specific print endpoint selector");
 need(printed.includes('keys(out,expected,')&&!printed.includes("keys(out,row.endpoints"),"compile map never requires the audit endpoint");
 need(printed.includes("Empty compile print map is NOT_QUERIED, not an empty dependency set"),"print-only semantics explicit");
 need(printed.includes("scope.allowed_axioms.includes(x)"),"printed audit axioms retain allowed-standard set");
 const queryGuard=segment(actual,"  const checkUniformAcceptedQuery=","  const attempted=");
 for(const required of [
  'compiled.status==="PASS"&&replayed.status==="PASS"&&audited.status==="PASS"',
  'same(compiled.observed_axioms,{}',
  'replayed.observed_axioms===null',
  'record.source_axiom_query_count===0&&record.source_axiom_query_status==="NOT_QUERIED"&&record.source_observed_axioms===null',
  'same(record.source_print_observations,compiled.observed_axioms',
  'same(record.source_print_observations,{}',
  'record.dependency_observation_origin==="IMPORTED_FULL12_AUDIT_AFTER_SAME_OBJECT_KERNEL_REPLAY"',
  'keys(audited.observed_axioms,row.audit_axiom_endpoints',
  'same(record.observed_axioms,audited.observed_axioms',
  'record.full_audit_example_count===1&&record.primary_explicit_arguments===12&&record.supplemental_explicit_arguments===0',
  'same(compiled.context_after,replayed.context_before',
  'same(replayed.context_after,audited.context_before',
  'same(record.object,audited.context_after[row.context_object]'
 ])need(queryGuard.includes(required),"shared accepted-map query guard "+required);
 const failureAt=actual.indexOf('if(e.terminal_outcome==="FAILURE")'),diagnosticAt=actual.indexOf('checkUniformAcceptedQuery(f,row,'),successAt=actual.indexOf('checkUniformAcceptedQuery(fresh,row,');
 need(diagnosticAt>0&&diagnosticAt<failureAt&&successAt>failureAt,"same query semantics checked on diagnostic and successful accepted maps");
 need(actual.includes('source_axiom_query_status:"NOT_QUERIED",source_observed_axioms:null,source_print_observations:{}'),"matched output preserves source query distinction");
 need(!actual.includes('same(fresh.source_observed_axioms,stages[')&&!actual.includes('"Same source/full imported audit axiom map'),"source and audit maps are never equated");
 need(actual.includes('same(stages[String(sr.number-2).padStart(2,"0")+"-compile"].observed_axioms,{}')&&actual.includes('keys(r.observed_axioms,sr.row.audit_axiom_endpoints'),"sequential epoch guard preserves separate source/audit observations");
 need(segment(old.verifier.body,"  const require =","  require(obj(input)")==segment(actual,"  const require =","  require(obj(input)"),"all lossless byte/numeric/fingerprint primitives literal");
 need(segment(old.verifier.body,"  function checkProcess(name, requirePass) {","  function printed(name,row) {")===segment(actual,"  function checkProcess(name, requirePass) {","  function printed(name,row) {"),"complete command/process/stream/environment/resource method literal");
 need(segment(old.verifier.body,"  const authored=","  const prior=scope.prior_native_costs")===segment(actual,"  const authored=","  const prior=scope.prior_native_costs"),"complete historical Foundation authority reader literal");
 need(segment(old.verifier.body,"  const numericTokens={};","  const common={")===segment(actual,"  const numericTokens={};","  const common={"),"all original numeric-token preservation literal");
 for(const guard of [
  'U.assertIdentity(U.rawIdentity(bytes),p,name+" exact original bytes")',
  'const a=U.parseLosslessJSON(U.utf8Decode(bytes))',
  'p.bytes===0 ? item.parts.length===0 : item.parts.length>0',
  'part.offset===offset',
  'piece.length<=32768',
  'require(offset===p.bytes,"Incomplete original parts")',
  'keys(input.raw_files,Object.keys(e.raw_file_records)',
  'require(expectedSuccess.includes(name)',
  'same(start.command,commands[name]',
  'same(r.context_before,epoch',
  'keys(after,[...Object.keys(epoch),path]',
  'same(after[p],epoch[p]',
  'same(r.context_after,epoch',
  'same(parent.initial_context_records,initial',
  'same(observedCompilers["before-native"].lean_identity,observedCompilers["after-native"].lean_identity',
  'same(a.compiler_observations,observedCompilers',
  'same(a.final_context_records,finalEpoch',
  'same(a.parent_context_epoch,baseEpoch'
 ])need(actual.includes(guard),"retained actual receipt/epoch guard "+guard);
 need(actual.includes('const expectedSuccess=["uniform-center-full12-foundation-validation.json"]')&&actual.includes('expectedSuccess.push("uniform-center-full12-acceptance.json","attempt-result.json")'),"exact uniform extra native original names");
 need(actual.includes('expectedSuccess.length===31&&new Set(expectedSuccess).size===31')&&actual.includes('Object.keys(raw).length<=31'),"31 original cardinality and bound");
 need(actual.includes('missingSuccess.length===0')&&actual.includes('keys(observedCompilers,["before-native","after-native"]'),"success requires all originals and both compiler observations");
 need(actual.includes('haveParent&&attempted.length===3&&Object.values(stages).every(r=>r.status==="PASS")'),"all three real stages mandatory");
 need(actual.includes('attempted.length===3 && Object.values(stages).every(r=>r.status==="PASS")'),"after-native compiler requires all three passes");
 const names=["compiler-before-native","01-compile","02-replay","03-audit","compiler-after-native"],expected=["uniform-center-full12-foundation-validation.json"];
 for(const n of names){
  for(const t of ["started.json","process-result.json","stdout.bin","stderr.bin"])expected.push("stages/"+n+"/"+t);
  if(n.startsWith("compiler-"))expected.push(n+".json");else expected.push("stage-inputs/"+n+".json","stage-results/"+n+".json");
 }
 expected.push("uniform-center-full12-acceptance.json","attempt-result.json");
 need(expected.length===31&&new Set(expected).size===31,"derived3x6 plus2x5 plus3 native originals");
 need(eq([...expected].sort(),[...producerOutput.raw_protocol.exact_success_members].sort()),"literal producer31 membership");
 need(eq([...expected].sort(),contract.native_raw.success_members),"new contract exact31 membership");
 need(actual.includes('parent.new_source_audit_files===2')&&actual.includes('scope.counts.initial_context_files===4')&&actual.includes('scope.counts.final_context_objects===2&&scope.counts.final_context_files===5'),"strict source/audit installation and object projection");
 need(actual.includes('Object.keys(finalEpoch).length===5&&Object.keys(finalEpoch).filter(p=>p.endsWith(".olean")).length===2'),"complete final2 objects/5 files");
 const acceptedCounts=segment(actual,"  const expectedCounts={","  for(const[k,v]of Object.entries(expectedCounts))");
 for(const text of ["fresh_module_count:1","fresh_full_endpoint_count:1","fresh_explicit_arguments:12","fresh_primary_explicit_arguments:12","fresh_supplemental_explicit_arguments:0","fresh_full_audit_examples:1","fresh_source_compilations:1","fresh_same_object_replays:1","fresh_full_imported_audits:1","final_context_objects:2","final_context_files:5","retained_prefix_recompilations:0","retained_prefix_replays:0","retained_prefix_audit_reruns:0"])
  need(acceptedCounts.includes(text),"exact accepted count "+text);
 need(actual.includes('attempt.status==="FAILED_NO_FULL_UNIFORM_CENTER_FULL12_ACCEPTANCE"')&&actual.includes('a.status==="UNIFORM_CENTER_ONE_MODULE_ONE_FULL_ENDPOINT12_ACCEPTED"'),"literal failed/successful producer status strings");
 need(actual.includes('status:"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION"')&&actual.includes('full_component_admission:false'),"partial original prefix remains diagnostic only");
 need(actual.includes('status:"MATCHED_UNIFORM_CENTER_FULL12_COMPONENT_ORIGINALS_PENDING_ROOT_HOST_ADMISSION"')&&actual.includes('full_host_or_archive_admission:false'),"native match leaves outer Root admission pending");
 need(actual.includes('a.claim_limit==="Only this exact generic full12 endpoint; no actual196 occurrence or first-hit conclusion."'),"generic full12 claim boundary preserved");
 need(actual.includes('explicit_arguments:12,native_stages:3,compiler_observation_count:2')&&actual.includes('parent_context_files:2,initial_context_files:4,final_context_files:5'),"matched result scope exact");
 for(const phrase of ["native_processes_executed_by_verifier:0","binary_payloads_acquired_or_authenticated_by_this_verifier:false","host_custody_or_archive_authenticated_by_this_verifier:false"])need(actual.includes(phrase),"honest native reader boundary "+phrase);
 need(eq(contract.selected.verifier.record,now.verifier.record)&&eq(contract.selected.input_template,now.template.record),"contract selects exact reader/template");
 need(contract.selected.verifier.entry==="verifyUniformCenterFull12Actual","contract entry");
 need(eq(contract.selected.native_controller,norm(producerPool[selectedNative.controller].record))&&eq(contract.selected.native_scope,norm(producerPool[selectedNative.scope].record)),"contract native body identities");
 need(eq(contract.selected.generic_decoder.record,input.generic_decoder.record)&&contract.selected.generic_decoder.unchanged===true,"literal generic decoder reusable only");
 need(contract.native_raw.generic_decoder_per_file_recovery_cap===8388608&&contract.native_raw.verifier_stream_cap===16777216&&contract.native_raw.verifier_JSON_cap===8388608,"existing decoder/actual recovery bounds explicit");
 need(contract.native_raw.binary_object_payloads==="ARTIFACT_ONLY_NOT_ACQUIRED_BY_THIS_VERIFIER","binary object payload remains outside native reader");
 need(contract.scope.modules===1&&contract.scope.endpoints===1&&contract.scope.explicit_arguments===12&&contract.scope.native_stages===3,"contract one/full12/three scope");
 need(eq(contract.full_interfaces[0].full_statements,target.full_statements),"contract retains whole original full12 interface");
 need(contract.historical_foundation_authority.authority.computed_git_blob===undefined&&norm(contract.historical_foundation_authority.authority).computed_git_blob==="13e2d761d4eebec5942198e0fe67983e635ff06e","historical authority retains its literal record shape");
 need(contract.semantics.source_observed_axioms===null&&contract.semantics.source_and_audit_axiom_maps_are_not_equated===true&&contract.semantics.empty_source_print_map_does_not_claim_empty_dependency_set===true,"contract no-query distinction");
 need(contract.semantics.same_query_semantics_required_in_successful_and_diagnostic_accepted_maps===true&&contract.semantics.complete_accepted_module_map_fields===18,"contract complete accepted-map query semantics");
 need(contract.separate_host_originals.copy_schema==="p196-uniform-center-full12-foundation-copy-v1"&&contract.separate_host_originals.required_originals===2&&contract.separate_host_originals.native_raw_members_added===0,"two external raw originals separate from31");
 for(const k of ["outer_export_schema","outer_export_prefix","outer_transfer_ids","outer_member_names","outer_decoder_source","outer_decoder_owner","current_originals"])need(contract.separate_host_originals[k]===null,"future outer protocol NULL "+k);
 for(const k of ["outer_host","outer_spec","outer_source_index","outer_actual_verifier","separate_binding_copy_decoder","current_external_host_authority"])need(contract.producer[k]===null,"no invented uniform outer producer "+k);
 need(Object.values(contract.current).every(x=>x===null)&&Object.values(input.current).every(x=>x===null),"all current observation/result slots NULL");
 need(Object.values(template.external_expected).every(x=>x===null)&&Object.values(contract.operations).every(x=>x===0)&&Object.values(input.operations).every(x=>x===0),"zero old-gate actual native fixture provider ref operations");
 need(recipe.includes("all22 NULL")&&recipe.includes("source_observed_axioms=null")&&recipe.includes("These maps must not be equated")&&recipe.includes("verifyUniformCenterFull12Actual"),"recipe exact actual input/query handoff");
 need(!recipe.includes("ANCESTRY3_HOST_BINDING")&&!recipe.includes("9100000000"),"no invented uniform outer frame namespace or IDs");
 need(contract.source_history.foundation_authority_schema_preserved==="p196-root179-critical-ancestry3-foundation-authority-v1","historical authority source label literal");
 need(contract.source_history.old741_539_788_1593_2917_121_source_or_proof_reruns===0,"old reviews remain reused not executed");
 return {
  schema:"p196-uniform-center-full12-actual-controls-source-checks-v1",
  status:"PASS_SOURCE_ONLY_NATIVE31_READER_AND_NULL_TEMPLATE",
  check_count:checks.length,checks,selected:input.selected,
  actual_entry:"verifyUniformCenterFull12Actual",
  component_index:input.producer_index.record,component_peer_index:input.producer_peer_index.record,
  literal_native:selectedNative,
  exact_native_success_members:[...expected].sort(),native_success_members:31,
  separate_original_roles:["materialized current binding","genuine current Foundation copy"],separate_originals:2,
  scopes:{modules:1,full_endpoints:1,explicit_arguments:12,native_stages:3,compiler_observations:2,parent:[1,2],initial:[1,4],final:[2,5]},
  source_query_status:"NOT_QUERIED",source_observed_axioms:null,source_print_observations:{},
  dependency_observation_origin:"IMPORTED_FULL12_AUDIT_AFTER_SAME_OBJECT_KERNEL_REPLAY",
  current_external_fields:22,current_external_values_all_null:true,
  full_inverse:{record:input.full_inverse.record,pairs:4,stages:totalStages,positions:totalPositions},
  unchanged_primitives:["lossless bytes and numbers","whole original fingerprint fields","complete process/command/streams/resource checks","historical Foundation authority","original numeric token reports"],
  actual_verifier_invocations:0,decoder_invocations:0,synthetic_fixture_invocations:0,old_gate_reexecutions:0,native_or_provider_or_ref_operations:0,
  qualification:"New source integration only. No current native output, copied object, compiler observation, LOG or separate binding original exists in this packet. The source has no query; only a genuine later full12 audit after same-object replay can supply dependency observations and support scoped acceptance."
 };
}
