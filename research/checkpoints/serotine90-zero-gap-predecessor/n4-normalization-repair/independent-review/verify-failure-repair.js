function verifyOriginal326FailureAndN4Repair(input) {
"use strict";
const U=Function(input.utility.raw+"\nreturn P196RawDataBytes;")(),checks=[];
const ok=(name,pass)=>checks.push({name,pass:pass===true});
const eq=(name,a,b)=>ok(name,U.equalLosslessValues(a,b));
const pin=r=>({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob??r.computed_git_blob??r.git_blob_sha1});
const identify=raw=>U.rawIdentity(U.utf8Encode(raw,U.LIMITS.logical_record_bytes));
const parse=raw=>U.parseLosslessJSON(raw).value;
const lex=x=>x&&typeof x==="object"&&x.source!==undefined?x.source:String(x);
const refs={log:"c35607ca6dad0eea9c9234f09ebd3f1220738c66",raw_index:"2a79c5f6aaf53b2fbb49d540136148d4456fbfcf",root_decoded:"992272c1283df83c017ac928ad2e7db9db95a9f8",decoder:"f0b23dd08e96aaad9b3dd705396340ac211bfee1",utility:"1d78ea55b85fed2cc301e3a398b0a5569ad07dfa",old_source:"673f66619f52acd35fedf116da3c52bd00d17335",repaired_source:"3d02955862ed2cd7ce231e2959026833ff5b79ff",unchanged_audit:"aec016117c26f5c24601173be1af376c776f2804",repair:"d7454f85888ec240b8e71aa7a5edd95e682054de",scope:"6ee47fc6b84f1a0c56f1e8ae58479d2b570e7ab3",spatial_source:"07931447f45f57d19d32a7da3333c0e3693cab30",spatial_audit:"a950288f604f1985e57e0dfbf9a7ebf030f76125",native_engine:"c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a",foundation:"8a865176625283648a8a20dd2411ed77670eb0a2"};
for(const [key,expected]of Object.entries(refs)){const actual=identify(input[key].raw);eq("whole."+key,pin(actual),pin(input[key].identity));ok("fixed."+key,actual.computed_git_blob===expected);}
const decode=Function(input.decoder.raw+"\nreturn decodeOriginal18NativeRaw;")();
const D=decode(input.log.raw,U,{expectedLog:input.log.identity,expectedFiles:14,expectedChunkBytes:32768}),root=parse(input.root_decoded.raw),index=parse(input.raw_index.raw);
ok("decoder.complete",D.status==="COMPLETE_HASH_JOINED_EXPORTED_MEMBERS"&&D.errors.length===0&&D.incomplete_transfers.length===0&&D.missing_members.length===0);
eq("decoder.original-counts",[D.file_count,D.begin_records,D.chunk_records,D.complete_records,D.raw_bytes],[14,14,13,14,115972]);
eq("decoder.matches-root-members",D.files,root.files);
const rows={};
for(const f of D.files){const bytes=U.decodeCanonicalBase64(f.base64,U.LIMITS.logical_record_bytes),id=U.rawIdentity(bytes),raw=U.utf8Decode(bytes,U.LIMITS.logical_record_bytes),row=index.files.find(r=>r.member===f.member);ok("original.index-member."+f.member,!!row);if(row)eq("original.identity."+f.member,id,row.record);rows[f.member]={raw,id,value:f.member.endsWith(".json")?parse(raw):null};}
const J=m=>rows[m].value,B=m=>rows[m].raw,P=m=>pin(rows[m].id);
const attempt=J("attempt-result.json"),proc=J("stages/01-compile/process-result.json"),started=J("stages/01-compile/started.json"),stage=J("stage-results/01-compile.json"),before=J("stage-inputs/01-compile.json"),aux=J("n4-ilean-original.json"),parent=J("compact25-validation.json"),compiler=J("compiler-before-native.json"),scope=parse(input.scope.raw);
const n4=scope.targets[0],spatial=scope.targets[1],module=n4.module,execution={source_commit:"f9e05c3e5a54d59df5bf59b59d3503efa482971e",base_commit:"5b2084843999327c1e461f736e7c90cd954b61dc",run_id:52056347090,job_id:160958945988,attempt:1};
for(const [k,v]of Object.entries(execution))eq("execution."+k,[attempt[k],index[k],input.expected_execution[k]],[v,v,v]);
ok("failure.no-fresh-acceptance",attempt.status==="FAILED_NO_FULL_TWO_MODULE_ACCEPTANCE"&&Object.keys(attempt.accepted_fresh_modules).length===0&&Object.keys(attempt.present_fresh_objects).length===0);
ok("failure.only-first-stage",attempt.last_started_stage==="01-compile"&&attempt.completed_stage_records.length===1&&attempt.completed_stage_records[0].name==="01-compile"&&attempt.completed_stage_records[0].module===module&&attempt.completed_stage_records[0].status==="FAILED");
ok("failure.spatial-not-started",!Object.values(rows).some(r=>r.value&&r.value.name==="04-compile")&&D.files.every(f=>!/^stages\/(?:02|03|04|05|06)-/.test(f.member)));
ok("failure.no-ledger-or-replay",attempt.canonical_ledger_written===false&&attempt.retained_prefix_native_runs===0&&attempt.provider_requests_by_component===0);
eq("failure.stage-receipt",pin(attempt.completed_stage_records[0].record),P("stage-results/01-compile.json"));
ok("process.real-exit1",proc.status==="FAILED"&&proc.returncode===1&&proc.timed_out===false&&proc.stream_limit_exceeded===false&&proc.failure===null&&proc.cleanup_error===null&&proc.interrupted_signal===null&&proc.residual_group_after_leader_exit===false&&proc.raw_streams_complete===true);
eq("process.elapsed-original-spelling",lex(proc.elapsed_seconds),"0.6584205209999254");
eq("process.command-consistency",[proc.command,stage.command,aux.command],[started.command,started.command,started.command]);
ok("process.strict-command",proc.command.includes("-DwarningAsError=true")&&proc.command.includes("-DautoImplicit=false")&&proc.command.includes("-DElab.async=false")&&proc.command.includes("-j1")&&proc.command.filter(x=>x==="-i").length===1&&proc.command.at(-1)===n4.context_source);
eq("process.raw-streams",[pin(proc.stdout),pin(proc.stderr)],[P("stages/01-compile/stdout.bin"),P("stages/01-compile/stderr.bin")]);
ok("process.stderr-empty",rows["stages/01-compile/stderr.bin"].id.bytes===0);
ok("failure.stage-is-unaccepted",stage.status==="FAILED"&&stage.kind==="compile"&&stage.classification==="NEW_SOURCE"&&stage.module===module&&stage.observed_axioms===null&&stage.canonical_replay_key===null&&stage.ledger_written===false&&stage.trace_synthesized===false);
ok("failure.post-stage-limits-explicit",stage.process===null&&stage.context_after===null&&stage.error.type==="RuntimeError");
eq("failure.exact-lines",[...B("stages/01-compile/stdout.bin").matchAll(/\.lean:(\d+):\d+: error: omega could not prove/g)].map(m=>Number(m[1])),[70,74,76]);
ok("failure.sorry-is-rejected-diagnostic",B("stages/01-compile/stdout.bin").includes("depends on axioms: [sorryAx]")&&stage.observed_axioms===null&&Object.keys(attempt.accepted_fresh_modules).length===0);

const budget=attempt.module_budget_observations[module];
ok("budget.only-N4-observed",Object.keys(attempt.module_budget_observations).length===1);
eq("budget.owner-caps",budget.module_limits,{cleanup_wall_seconds:3,native_cpu_seconds:1190,native_wall_seconds:1190});
eq("budget.stage-ceilings",budget.stage_limits,{cpu_seconds:1200,wall_seconds:1200});
ok("budget.cumulative-no-reset",budget.budget_reset_between_native_stages===false&&budget.historical_owner_charges_changed===false&&budget.final_process_cleanup_ceiling_seconds===3&&budget.status==="FAILED_NO_MODULE_COMPLETION");
eq("budget.actual-child-cpu-spelling",lex(budget.measured_child_cpu_seconds),"0.604861");
ok("budget.failure-was-not-exhaustion",Number(lex(proc.elapsed_seconds))<1190&&Number(lex(budget.measured_child_cpu_seconds))<1190&&proc.virtual_memory_bytes===8589934592&&proc.default_stack_unchanged===true);
ok("aux.partial-only",aux.status==="FAILED_OR_PARTIAL_COMPILER_OUTPUT"&&aux.part_of_strict_context===false&&aux.separate_mathematical_credit===0&&aux.Foundation_ilean_created===false&&aux.partial_record_error===null);
eq("aux.original-source",pin(aux.source),pin(input.old_source.identity));
eq("aux.partial-record",pin(aux.record),{bytes:20451,sha256:"350950364d243312be6a27638f5c4480380deb2410db25f1ba5fc7260f25412d",git_blob:"9d2563913b75146a9d493dbba100bfb59bf0da85"});
ok("aux.original-command-path",aux.command[aux.command.indexOf("-i")+1].endsWith("/evidence/"+aux.evidence_path)&&aux.compile_stage==="01-compile"&&aux.failure!==null);
ok("compiler.strict-before-native",compiler.status==="EXACT_VERSION_PASSED"&&compiler.stderr_used_for_version===false&&compiler.phase==="before-native"&&compiler.process.returncode===0&&compiler.lean_identity.sha256===scope.runtime.lean_sha256&&compiler.version===scope.runtime.expected_version);
eq("compiler.raw-stdout",pin(compiler.process.stdout),P("stages/compiler-before-native/stdout.bin"));
eq("compiler.raw-stderr",pin(compiler.process.stderr),P("stages/compiler-before-native/stderr.bin"));
ok("parent.actual25-60-restored",parent.status==="EXACT25_PARENT_OBJECTS_AND_FULL60_CONTEXT_RESTORED"&&parent.retained_objects===25&&parent.retained_context_files===60&&Object.keys(parent.parent_object_epoch).length===25&&Object.keys(parent.parent_context_epoch).length===60&&parent.new_source_audit_files===4);
eq("parent.declared-admitted25",parent.native_parent,scope.admitted_parent);
eq("parent.genuine-ledger",parent.whole_genuine_ledger,scope.parent_contract.genuine_current295_ledger);
ok("parent.no-native-rerun",parent.accepted_object_recompilations===0&&parent.accepted_object_replays===0&&parent.new_source_compilations===0&&parent.canonical_ledger_written===false&&parent.trace_synthesized===false);
eq("context.two-before-records",before.context_before,stage.context_before);
ok("context.exact64-before",Object.keys(before.context_before).length===64);
ok("context.retained60-unchanged-before-stage",Object.entries(parent.parent_context_epoch).every(([k,v])=>U.equalLosslessValues(before.context_before[k],v)));
eq("context.N4-physical-source",pin(before.source),pin(input.old_source.identity));
eq("context.Foundation-only-direct",Object.keys(before.direct_dependency_objects),["P196.Foundations.LychrelDigitSums"]);
eq("context.Foundation-original-object",before.direct_dependency_objects["P196.Foundations.LychrelDigitSums"],parent.parent_object_epoch["P196.Foundations.LychrelDigitSums"]);
eq("scope.full7-and-full9",scope.targets.map(r=>r.full_statements.map(x=>x.explicit_arguments)),[[7],[9]]);
eq("scope.actual-native16",scope.counts.explicit_arguments,16);
for(const [row,src,audit]of [[n4,input.old_source.raw,input.unchanged_audit.raw],[spatial,input.spatial_source.raw,input.spatial_audit.raw]]){
 eq("scope.source-pin."+row.module,pin(identify(src)),pin(row.source));
 eq("scope.audit-pin."+row.module,pin(identify(audit)),pin(row.audit));
 for(const st of row.full_statements)ok("scope.complete-interface."+st.endpoint,src.split(st.public_header+" := by").length-1===1&&audit.split(st.full_header+st.header_delimiter).length-1===1&&audit.split(st.full_call).length-1===1);
 eq("context.selected-source."+row.module,pin(before.context_before[row.context_source]),pin(row.source));
 eq("context.selected-audit."+row.module,pin(before.context_before[row.context_audit]),pin(row.audit));
}
const match=input.log.raw.match(/N4_SPATIAL323_CUSTODY (\{[^\n]+\})/);
ok("custody.literal-summary-present",!!match);
const custody=match?parse(match[1]):null;
if(custody){ok("custody.observed-complete-inventory",custody.status==="COMPLETE_OUTPUT_INVENTORY"&&custody.files===364&&custody.custody_errors===0&&custody.unverified_files===0&&custody.fallback_upload_paths.length===0&&custody.native_acceptance===false);
 eq("custody.observed-single-intake",custody.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1});
 ok("custody.historical-carriers-observed",custody.whole_current323_verified===true&&custody.retained_compact320_verified===true);
 eq("custody.artifact-only-binding",pin(custody.binding_record),{bytes:99065,sha256:"124370e78eda9edf373de2e85a2e6b4f6126d9c30229a27b3808cc9c9cc25023",git_blob:"d8519f78020b79d3d6788e0e35b4b546c517b90c"});
}
ok("custody.original-upload-summary",input.log.raw.includes("SHA256 digest of uploaded artifact zip is 2299eb5d58b944937509af1e870567b107d47060ffc9b716d0d0e0a709fc2dc7")&&input.log.raw.includes("Final size is 2603836719 bytes. Artifact ID is 17954721593"));
const old=input.old_source.raw,next=input.repaired_source.raw,repair=parse(input.repair.raw);
const insertions=[
 ["  obtain ⟨hLow2, hHigh1⟩ := folded_carry_transition v V 1 (by omega) hv.2.2.2.1\n","  simp only [Nat.reduceAdd, hL1] at hLow2\n"],
 ["  have hEmit2 := growing_next_emission v V 1 hv (by omega) hG\n","  simp only [Nat.reduceAdd] at hEmit2\n"],
 ["  have hEmit3 := growing_next_emission v V 2 hv (by omega) hG\n","  simp only [Nat.reduceAdd] at hEmit3\n"]];
eq("repair.exact-spans",repair.changes,insertions.map(([before,added])=>({before,after:before+added})));
let forward=old,reverse=next;
for(const [anchor,added]of insertions){ok("repair.unique-anchor."+added.trim(),forward.split(anchor).length-1===1);forward=forward.replace(anchor,anchor+added);}
for(const [anchor,added]of [...insertions].reverse())reverse=reverse.replace(anchor+added,anchor);
ok("repair.forward-whole-exact",forward===next);ok("repair.reverse-whole-exact",reverse===old);
const start=old.indexOf("theorem one_six_high_third"),end=old.indexOf(" := by",start)+6,header=old.slice(start,end);
ok("repair.full7-header-literal",next.includes(header));
ok("repair.private-helper-literal",next.includes(old.slice(old.indexOf("private theorem growing_next_emission"),old.indexOf("\ntheorem one_six_high_third"))));
ok("repair.imports-options-literal",next.slice(0,next.indexOf("private theorem"))===old.slice(0,old.indexOf("private theorem")));
ok("repair.correct-before-first-use",next.indexOf("simp only [Nat.reduceAdd, hL1] at hLow2")<next.indexOf("have hFirstCases")&&next.indexOf("simp only [Nat.reduceAdd] at hEmit2")<next.indexOf("have hDelayedLower")&&next.indexOf("simp only [Nat.reduceAdd] at hEmit3")<next.lastIndexOf("  omega"));
ok("repair.unchanged-audit",repair.unchanged_full7_audit===input.unchanged_audit.identity.computed_git_blob);
ok("repair.source-only",repair.status==="SOURCE_ONLY_UNCOMPILED"&&repair.native_execution===false);
ok("diagnostic.literal-index-atoms",B("stages/01-compile/stdout.bin").includes("v (1 + 1)")&&B("stages/01-compile/stdout.bin").includes("nextColumns v V (2 + 1)")&&B("stages/01-compile/stdout.bin").includes("carry v (V - (1 + 1))"));
ok("foundation.exact-existing-cell-law",input.foundation.raw.includes("carry q (i + 1) = (q i + carry q i) / 10 ∧")&&input.foundation.raw.includes("carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"));
ok("evidence.no-post-stage-promotion",input.native_engine.raw.includes('"context_before": before, "context_after": after')&&stage.context_after===null);
const failed=checks.filter(r=>!r.pass);
return {schema:"p196-original326-failure-n4-repair-independent-checks-v1",status:failed.length?"FAIL":"PASS_EXACT_FAILED_ATTEMPT_AND_SOURCE_REPAIR_ASSESSMENT",passed:checks.length-failed.length,failed:failed.length,checks:checks.length,original_outcome:"N4_FIRST_COMPILE_EXIT1_NO_ACCEPTED_MODULE_SPATIAL_NOT_STARTED",repair_status:"SOURCE_ONLY_UNCOMPILED",post_stage_context_verified:false,partial_ilean_is_acceptance:false,original_endpoint_requests:0,native_execution:false,results:checks};
}

