"use strict";
function checkOldestAuditActualVerifierSource(input,U){
 const checks=[];function check(id,ok){if(!ok)throw Error("Actual verifier source check: "+id);checks.push({id,status:"PASS"});}
 const eq=(a,b)=>U.equalLosslessValues(a,b);
 const pin=r=>({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob||r.computed_git_blob});
 const rec=s=>pin(U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes)));
 const at=ref=>{if(!input.pool[ref])throw Error("Missing complete source "+ref);return input.pool[ref];};
 const selected=role=>{const row=input.selected.find(x=>x.role===role);if(!row)throw Error("Missing "+role);return at(row.body_ref);};
 const provenance=name=>at(input.provenance[name].body_ref);
 check("source-input-schema",input.schema==="p196-original18-oldest-audit-actual-complete-source-input-v1");
 check("no-actual-fixture-or-provider-action",Object.values(input.operations).every(x=>x===0));
 check("complete-selected3",input.selected.length===3&&new Set(input.selected.map(x=>x.path)).size===3);
 for(const[key,x]of Object.entries(input.pool))check("whole-source-"+key,eq(rec(x.body),pin(x.record))&&key===x.record.git_blob);
 for(const x of input.selected)check("selected-"+x.role,eq(pin(x.record),pin(at(x.body_ref).record)));
 const source=selected("actual_verifier").body,template=JSON.parse(selected("null_actual_input_template").body),contract=JSON.parse(selected("actual_output_contract").body);
 const scope=JSON.parse(provenance("native_scope").body),host=JSON.parse(provenance("host_scope").body),controller=provenance("native_controller").body,baseline=provenance("baseline_verifier").body,decoder=provenance("native_decoder").body,exporter=provenance("native_exporter").body;
 check("current-native-selected",provenance("native_controller").record.git_blob==="6d494e5b926c8b71a9022448b24c38aebcb952fa"&&provenance("native_scope").record.git_blob==="164b834247ad4e7163eb16ce0d80c6c763670dd0");
 check("literal-reviewed-baseline",provenance("baseline_verifier").record.git_blob==="94b84f5b76c5e43b653a4d0c45723ee695cc0bb1");
 check("native-byteutility-literal",provenance("byte_utility").record.git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
 check("reviewed-host-only",provenance("host_source").record.git_blob==="0308853b93a74551021aabdc33bf173dd85cb0d0"&&provenance("host_scope").record.git_blob==="a9e8247264858468b771513e954f2660f15f9950");
 for(const x of input.reused_blocks){check("literal-primitive-source-"+x.name,baseline.slice(x.baseline_offset,x.baseline_offset+x.body.length)===x.body);check("literal-selected-primitive-"+x.name,source.slice(x.selected_offset,x.selected_offset+x.body.length)===x.body&&eq(rec(x.body),pin(x.record)));}
 check("four-complete-primitive-blocks",eq(input.reused_blocks.map(x=>x.name),["preamble","process","printed","epoch"]));
 const entry=Function(source+";return verifyOriginal18OldestAuditResumeActual;")();
 check("entry-parses-without-invocation",typeof entry==="function");
 check("no-network-native-or-filesystem-code",!/\b(?:fetch|eval|require|spawn|execSync|readFileSync|writeFileSync)\s*\(/.test(source.replace(/\brequire\s*\(/g,"guard("))&&!/\b(?:tools\.|process\.env|Deno\.|Bun\.|https?:\/\/)/.test(source));
 check("contract-selected-verifier",eq(pin(contract.verifier),pin(selected("actual_verifier").record))&&eq(pin(contract.input_template),pin(selected("null_actual_input_template").record)));
 check("template-schema",template.schema==="p196-original18-oldest-audit-resume-actual-input-v1");
 check("template-current-empty",Object.keys(template.raw_files).length===0&&Object.keys(template.external_expected).length===21&&Object.values(template.external_expected).every(x=>x===null));
 check("template-source-scope-exact",eq(rec(template.fixed_scope.body),pin(provenance("native_scope").record)));
 check("template-host-scope-exact",eq(rec(template.fixed_host_spec.body),pin(provenance("host_scope").record)));
 const root=template.historical_authority.root,peer=template.historical_authority.peer;
 check("root-authored-whole-pin",eq(rec(root.body),pin(root.record))&&root.record.git_blob==="86b414d686f7201720f2277c8a6e2da1998b8ef0");
 check("peer-authored-whole-pin",eq(rec(peer.body),pin(peer.record))&&peer.record.git_blob==="7714a8420c5842cbae920e18a913a8d61069045b");
 const r=JSON.parse(root.body),p=JSON.parse(peer.body),row=scope.targets[0];
 check("complete-historical-execution-tuples",eq(r.execution,{...scope.original356.execution,terminal_outcome:"FAILURE"})&&eq(p.execution,{...scope.original356.execution,terminal_outcome:"FAILURE"}));
 check("verifier-preserves-historical-terminal-failure",(source.match(/execution,\{\.\.\.prior\.execution,terminal_outcome:"FAILURE"\}/g)||[]).length===2);
 check("historical-root-two42",r.accepted_module_count===2&&r.accepted_full_endpoint_count===4&&r.accepted_explicit_arguments===42&&r.accepted_native_stages===6);
 check("historical-oldest-pending",r.provisional_oldest.full_endpoint_admitted===false&&p.oldest.full_endpoint_admitted===false&&p.oldest.compile_and_kernel_replay_passed===true);
 check("historical-oldest-byte-source",eq(pin(r.provisional_oldest.record),pin(scope.original356.compiled_replayed_object))&&eq(pin(r.provisional_oldest.source),pin(row.source)));
 check("authored-root-peer-parser-correct",source.includes('textBytes(input.historical_authority.root,rootPin,"pinned authored final Root356",true)')&&source.includes('textBytes(input.historical_authority.peer,peerPin,"pinned authored independent356",true)'));
 check("genuine-original-parser-lossless",source.includes("U.parseLosslessJSON(U.utf8Decode(bytes)).value")&&source.includes("const parsed=U.parseLosslessJSON(U.utf8Decode(bytes))"));
 check("all64-template-originals",Object.keys(template.historical_original356).length===64&&scope.original_files.length===64);
 let rawTotal=0;const historical={};
 for(const file of scope.original_files){
  const item=template.historical_original356[file.member],bytes=U.decodeCanonicalBase64(item.base64),id=pin(U.rawIdentity(bytes));
  check("historical-byte-"+file.member,eq(id,pin(file.record))&&eq(id,pin(item.record)));
  rawTotal+=bytes.length;if(file.member.endsWith(".json"))historical[file.member]=U.parseLosslessJSON(U.utf8Decode(bytes)).value;
 }
 check("complete64-byte-total",rawTotal===1400938);
 const c=historical["stage-results/07-compile.json"],rp=historical["stage-results/08-replay.json"],f=historical["stage-results/09-audit.json"];
 check("genuine-original07-08-completed",c.status==="PASS"&&rp.status==="PASS");
 check("genuine-original-lossless-epoch-chain",eq(c.context_after,rp.context_before)&&eq(rp.context_before,rp.context_after)&&eq(rp.context_after,f.context_before));
 check("genuine-original09-failed-null",f.status==="FAILED"&&f.process===null&&f.context_after===null);
 check("no-original-after-or-acceptance",!Object.hasOwn(historical,"compiler-after-native.json")&&!Object.hasOwn(historical,"original18-remaining3-acceptance.json"));
 check("original-source-axiom-parser",source.includes('oldPrintText.matchAll')&&source.includes('oldPrints.length===1')&&source.includes('"Genuine original07 raw source axioms"'));
 check("original-official-replay-no-axiom-invention",source.includes('oldReplay.observed_axioms===null')&&source.includes('["-v",row.module]'));
 check("original-compiler-source-join",source.includes("originalCompiler.version===scope.runtime.expected_version")&&source.includes("originalCompiler.lean_identity.sha256===scope.runtime.lean_sha256")&&source.includes('"Original strict compiler stdout"'));
 check("original-strict-warning-flags",source.includes('oldCompile.command.slice(1,5),["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]'));
 check("original-source-object-audit-pins",source.includes('pinned(originalEpoch[row.context_object],prior.compiled_replayed_object')&&source.includes('pinned(originalEpoch[row.context_source],row.source')&&source.includes('pinned(originalEpoch[row.context_audit],prior.failed_audit'));
 check("complete-original-public18",eq(r.provisional_oldest.full_statements,row.full_statements)&&row.full_statements.length===1&&row.full_statements[0].explicit_arguments===18&&source.includes('same(completed.full_statements,row.full_statements'));
 check("native-no-compile-no-replay-scope",scope.counts.source_compiles===0&&scope.counts.same_object_replays===0&&scope.counts.native_stages===1&&scope.counts.full_imported_audits===1);
 check("only-current-audit-command",source.includes('"01-audit":[lean,...flags,"--root="+cwd,row.context_audit]')&&!source.includes('const stageRows=[]'));
 check("exact-binding-scheme",source.includes('root.schema==="p196-original18-oldest-audit-resume-run-binding-v1"')&&source.includes('root.state==="ROOT_BOUND_AUTHENTICATED_CURRENT356_AUDIT_ONLY"'));
 check("both-raw-bindings-identical",source.includes("e.root_component_binding.body===e.effective_component_binding.body")&&source.includes('for(const k of Object.keys(root))same(root[k],binding[k]'));
 check("current-identity-required",source.includes('for(const k of [...execution,"workflow_name","job_name"])')&&source.includes('e.whole_current356_authenticated===true')&&source.includes("e.host_actual_output_review"));
 check("current-not-historical356",source.includes("e.source_commit!==prior.execution.source_commit")&&source.includes("e.run_id!==prior.execution.run_id")&&source.includes("e.job_id!==prior.execution.job_id"));
 check("outer-host-authority-required",source.includes('root.root_input_review===e.host_source_review')&&source.includes('pinned(root.parent_root_admission_record,rootPin')&&source.includes('pinned(root.parent_independent_review_record,peerPin'));
 check("direct-root-paths",source.includes('binding.input_root===e.runner_temp+"/"+host.paths.materialized_input_directory')&&source.includes('binding.runtime_root===e.runner_temp+"/"+host.paths.runtime_directory')&&source.includes('binding.whole_current_carrier_custody===e.runner_temp+"/"+host.paths.output_directory+"/"+host.paths.archive'));
 check("no-old-compact-substitution",!source.includes("whole_compact_carrier_custody")&&!source.includes("accepted340_object")&&!source.includes("accepted352_objects"));
 check("raw-native-member-bounds",source.includes("expectedSuccess.includes(name)")&&source.includes("keys(input.raw_files,Object.keys(e.raw_file_records)")&&source.includes('name.endsWith(".bin")?16777216:8388608'));
 check("canonical-complete-part-transport",source.includes("U.decodeCanonicalBase64")&&source.includes("part.offset===offset")&&source.includes("offset===p.bytes")&&source.includes("piece.length<=32768"));
 check("nineteen-raw-not-bindings",source.includes("expectedSuccess.length===19")&&contract.native_raw.success_file_count===19&&!contract.native_raw.success_members.some(n=>n.includes("component-binding")));
 const expected=[];for(const n of["compiler-before-native","01-audit","compiler-after-native"]){for(const t of["started.json","process-result.json","stdout.bin","stderr.bin"])expected.push("stages/"+n+"/"+t);if(n.startsWith("compiler-"))expected.push(n+".json");else expected.push("stage-inputs/"+n+".json","stage-results/"+n+".json");}expected.push("oldest-audit-resume-parent-validation.json","oldest-audit-resume-acceptance.json","attempt-result.json");
 check("exact19-contract-members",eq([...expected].sort(),[...contract.native_raw.success_members].sort())&&new Set(expected).size===19);
 check("single-current-stage-disposition",source.includes("attempt.completed_stage_records.length<=1")&&source.includes('attempt.completed_stage_records.length===(hasAudit?1:0)'));
 check("both-compiler-observations-success",source.includes('keys(observedCompilers,["before-native","after-native"]')&&source.includes('same(observedCompilers["before-native"].lean_identity,observedCompilers["after-native"].lean_identity'));
 check("both-compiler-process-raw",source.includes('same(c.process,p,"Compiler embedded/separate process")')&&source.includes('Strict compiler stdout version'));
 check("restore-complete-original89",source.includes('same(parentValidation.original_stage08_context,originalEpoch')&&source.includes('checkEpoch(restored,revised')&&source.includes('parentValidation.restored_objects===34&&parentValidation.restored_context_files===89'));
 check("restore-only-audit-change",source.includes('const revised={...scope.original_context_projection,[row.context_audit]:nativePin(row.audit)}')&&source.includes('same(parentValidation.audit_replacement,{before:prior.failed_audit,after:nativePin(row.audit),public_type_changed:false,compiled_source_changed:false}'));
 check("restoration-host-authorities",source.includes('pinned(parentValidation.root_admission_record,rootPin')&&source.includes('pinned(parentValidation.independent_review_record,peerPin')&&source.includes('pinned(parentValidation.host_validation_record,root.host_parent_validation_record'));
 check("whole-carrier-fingerprint-bound",source.includes('fingerprint(wholeCarrier,"Whole current356 carrier",prior.archive_record.bytes)')&&source.includes("wholeCarrier.sha256===prior.archive_record.sha256"));
 check("full-audit-input-and-imports",source.includes('si.full_interface_count===1')&&source.includes('keys(stage.direct_dependency_objects,row.imports')&&source.includes('same(si.source,restored[row.context_source]'));
 check("complete-full18-axioms-equality",source.includes('observedAxioms=printed("01-audit",row,"audit")')&&source.includes('same(observedAxioms,oldCompile.observed_axioms'));
 check("no-stage-source-object-mutation",source.includes('same(stage.context_after,restored')&&source.includes('same(acceptance.final_context_records,restored'));
 check("same-object-completion-fingerprint",source.includes('same(completed.object,restored[row.context_object]')&&source.includes('pinned(completed.object,prior.compiled_replayed_object'));
 check("complete-current-audit-reference",source.includes('same(completed.current_audit_record,attempt.completed_stage_records[0].record')&&source.includes('pinned(completed.current_audit_record,rawPin("stage-results/01-audit.json")'));
 check("complete-final34-89",source.includes('acceptance.final_context_objects===34&&acceptance.final_context_files===89'));
 check("measured-prior-cost-lexemes",source.includes('numericLexeme(oldCosts[key])===text')&&source.includes('(n+d-1n)/d===BigInt(debit)')&&source.includes('[["cumulative_charged_wall_seconds",1000],["cumulative_charged_cpu_seconds",894]]'));
 check("one-current-cost-charge",source.includes('same(c.conservative_prior_debit,scope.prior_native_costs')&&source.includes('a===debit+b')&&source.includes('["cumulative_charged_cpu_seconds","current_measured_child_cpu_seconds",894]'));
 check("nominal1800-group1200",source.includes('same(c.unchanged_aggregate_caps,{wall_seconds:1800,cpu_seconds:1800}')&&source.includes('same(c.cumulative_group_caps,{wall_seconds:1200,cpu_seconds:1200}'));
 check("available200-306",source.includes("const availableGroupWall=200,availableGroupCPU=306;")&&contract.success.current_available_before_costs.wall_seconds===200&&contract.success.current_available_before_costs.cpu_seconds===306);
 check("new-costs-strict-caps",source.includes('between(c.cumulative_charged_wall_seconds,0,1200')&&source.includes('between(c.cumulative_charged_cpu_seconds,0,1200'));
 check("measured-cpu-distinguished",source.includes('c.prior_debit_is_measurement===false&&c.prior_completed_child_cpu_is_measured===true'));
 check("no-current-cost-from-missing-fields",!source.includes("aggregate_native_wall_seconds"));
 check("attempt-cost-time-order",source.includes('cmp(acceptedCosts.current_attempt_wall_seconds,costs.current_attempt_wall_seconds)<=0')&&source.includes('cmp(acceptedCosts.current_measured_child_cpu_seconds,costs.current_measured_child_cpu_seconds)<=0'));
 check("no-success-projection-on-failure",source.includes('if(e.terminal_outcome==="FAILURE")')&&source.includes('MATCHED_PARTIAL_OR_FAILED_AUDIT_ONLY_ORIGINALS_NO_NEW_ADMISSION')&&source.includes('candidate_completed_endpoint_count:0'));
 check("partial-members-kept",source.includes("missing_success_members:missingSuccess")&&source.includes("observed_audit_stage:stage")&&source.includes("native_failure:attempt.failure"));
 check("no-after-failure-epoch-inference",source.includes('attempt.failed_stage_context_after_is_not_inferred===true')&&!source.includes('stage.context_after===null&&stage.status==="PASS"'));
 check("one-candidate-not-root-admission",source.includes('candidate_completed_endpoint_count:1')&&source.includes('root_full18_admission:false')&&source.includes('MATCHED_OLDEST_FULL18_AUDIT_ONLY_ORIGINALS_PENDING_ROOT_HOST_ADMISSION'));
 check("no-object-bytes-acquired",source.includes("object_bytes_acquired_by_verifier:false")&&source.includes("provider_or_archive_requests_by_verifier:0"));
 check("native19-protocol-literal",provenance("native_exporter").record.git_blob==="690777b2d99c3ea6284581dbe5f4f1c423d58e91"&&provenance("native_decoder").record.git_blob==="f0b23dd08e96aaad9b3dd705396340ac211bfee1");
 for(const tag of["ORIGINAL18_NATIVE_RAW_BEGIN","ORIGINAL18_NATIVE_RAW_CHUNK","ORIGINAL18_NATIVE_RAW_COMPLETE"])check("protocol-"+tag,decoder.includes(tag)&&exporter.includes(tag));
 check("decoder-initial-log-pinned",decoder.includes('options.expectedLog')&&decoder.includes('U.assertIdentity(logRecord, options.expectedLog'));
 check("decoder-32768-supported",decoder.includes("options.expectedChunkBytes")&&contract.native_raw.limits.native_chunk_bytes===32768);
 check("decoder8MiB-qualification",decoder.includes("fileBytes:8388608")&&contract.native_raw.limits.generic_decoder_file_bytes===8388608&&contract.native_raw.limits.native_stream_bytes===16777216&&contract.native_raw.qualification.includes("stricter"));
 check("separate-bindings880",contract.separate_bindings.prefix==="OLDEST_AUDIT_HOST_BINDING"&&contract.separate_bindings.first_transfer_id===8800000000&&contract.separate_bindings.maximum_files===2&&contract.separate_bindings.native_raw_members_added===0&&eq(contract.separate_bindings,host.host_binding_export));
 check("current-output-fields-null",contract.current_execution===null&&contract.current_output_artifacts===null&&contract.current_actual_result===null&&Object.keys(contract.current_raw_files).length===0);
 check("contract-actions-zero",Object.values(contract.operations).every(x=>x===0));
 const inv=input.inverse;check("three-complete-inverse-pairs",inv.pair_count===3&&inv.stage_count===6&&inv.position_count===6&&inv.pairs.length===3);let stages=0,positions=0;
 for(const pair of inv.pairs){
  let current=at(pair.before.body_ref).body;check("pair-before-"+pair.role,eq(rec(current),pin(pair.before.record)));
  for(let i=0;i<pair.stages.length;i++){
   const st=pair.stages[i],old=current;check("stage-before-"+pair.role+"-"+i,eq(rec(old),pin(st.before_record)));
   const inverse=[];let delta=0,last=-1;
   for(const p of st.positions){const a=at(p.before_ref).body,b=at(p.after_ref).body;check("span-"+pair.role+"-"+i,p.offset>=last&&old.slice(p.offset,p.offset+a.length)===a);inverse.push({offset:p.offset+delta,before:b,after:a});delta+=b.length-a.length;last=p.offset+a.length;}
   for(const p of [...st.positions].reverse()){const a=at(p.before_ref).body,b=at(p.after_ref).body;current=current.slice(0,p.offset)+b+current.slice(p.offset+a.length);}
   check("stage-after-"+pair.role+"-"+i,eq(rec(current),pin(st.after_record)));let back=current;
   for(const p of inverse.reverse()){check("inverse-span-"+pair.role+"-"+i,back.slice(p.offset,p.offset+p.before.length)===p.before);back=back.slice(0,p.offset)+p.after+back.slice(p.offset+p.before.length);}
   check("stage-inverse-"+pair.role+"-"+i,back===old);stages++;positions+=st.positions.length;
  }
  check("pair-selected-"+pair.role,current===at(pair.after.body_ref).body);
 }
 check("full-inverse6-6",stages===6&&positions===6);
 return{schema:"p196-original18-oldest-audit-actual-source-checks-v1",status:"PASS_SOURCE_ONLY_NO_CURRENT_INVOCATION",check_count:checks.length,checks,selected:input.selected.map(x=>({path:x.path,record:x.record})),full_inverse:{pairs:3,stages:6,positions:6},native_success_originals:19,separate_binding_originals:2,historical_originals:64,full_endpoint_arguments:18,current_run:null,current_actual_result:null,authorship:input.authorship,operations:input.operations,qualification:"The verifier entry was parsed as source, never invoked. No actual/synthetic current output fixture or older source suite was run."};
}
