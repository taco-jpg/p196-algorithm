
function reviewOriginal60ReceiptPreparation(input,P){
 const checks=[];const ck=(id,ok)=>checks.push({id,pass:!!ok});const eq=(id,a,b)=>ck(id,P.equal(a,b));
 function pin(id,raw,expected){const got=P.textPin(raw);for(const k of ["git_blob","bytes","sha256"])eq(id+"."+k,got[k],expected[k]);}
 for(const [key,value] of Object.entries(input.artifacts)){pin("artifact."+key,value.raw,value.identity);ck("artifact."+key+".full_readback",value.readback===true);}
 const raw=input.helper.raw,parent=input.parent.raw,I=input.inverse.parsed,A=input.api.parsed,J=input.interface.parsed;
 eq("api.complete_source",A.complete_helper_source,raw);eq("api.helper",A.helper,input.helper.identity);eq("api.parent",A.parent,input.parent.identity);
 eq("api.inverse",A.inverse,input.inverse.identity);eq("api.interface",A.interface,input.interface.identity);
 eq("inverse.original_source",I.original_source,parent);eq("inverse.current_source",I.current_source,raw);
 eq("inverse.parent",I.parent,input.parent.identity);eq("inverse.current",I.current,input.helper.identity);
 eq("inverse.count",I.operations.length,38);
 let forward=parent;
 I.operations.forEach((o,i)=>{eq("inverse.forward."+i+".kind",o.operation,"replace_exact_text");eq("inverse.forward."+i+".before",forward.slice(o.offset_utf16,o.offset_utf16+o.before.length),o.before);forward=forward.slice(0,o.offset_utf16)+o.after+forward.slice(o.offset_utf16+o.before.length);eq("inverse.forward."+i+".after",forward.slice(o.offset_utf16,o.offset_utf16+o.after.length),o.after);});
 eq("inverse.whole_forward",forward,raw);
 let backward=raw;
 [...I.operations].reverse().forEach((o,j)=>{eq("inverse.backward."+j+".after",backward.slice(o.offset_utf16,o.offset_utf16+o.after.length),o.after);backward=backward.slice(0,o.offset_utf16)+o.before+backward.slice(o.offset_utf16+o.after.length);eq("inverse.backward."+j+".before",backward.slice(o.offset_utf16,o.offset_utf16+o.before.length),o.before);});
 eq("inverse.whole_backward",backward,parent);
 const marker="const ORIGINAL60_BASELINE=",begin=raw.indexOf(marker)+marker.length,end=raw.indexOf("\n};",begin)+2;
 const B=JSON.parse(raw.slice(begin,end));
 eq("baseline.api",B,A.baseline);eq("baseline.interface_original",B.original,J.original);eq("baseline.interface_fixed",B.fixed_inputs,J.fixed_inputs);
 eq("baseline.counts",[B.selected_sources,B.ordered_audits,B.accepted_provider_count,B.consumed_source_count],[72,449,1038,710]);
 const fixed={selection:input.selection,registry:input.registry,ledger:input.ledger,canonical59:input.canonical59,adoption59:input.adoption59};
 for(const [name,value]of Object.entries(fixed))eq("baseline.fixed."+name,B.fixed_inputs[name],value.identity);
 const act=input.activation.parsed;eq("activation.original",B.original,act.original);eq("activation.script",B.recovery_script,act.script_pin);eq("activation.workflow",B.recovery_workflow,act.workflow_pin);eq("activation.pin",B.recovery_activation_git_blob,input.activation.identity.git_blob);eq("activation.policy",B.publication_policy,act.publication);eq("activation.evidence_only",act.source_compilation_authorized,false);
 eq("baseline.pending_future",B.required_future_pins,{manifest:null,publication:null,file_index:null,recovery_summary:null});
 const rec=input.canonical59.parsed,ad=input.adoption59.parsed,sel=input.selection.parsed,reg=input.registry.parsed,ledger=input.ledger.parsed;
 eq("canonical.registry",rec.accepted_registry_after,input.registry.identity);eq("adoption.registry",ad.accepted_registry_after,input.registry.identity);
 eq("canonical.ledger",rec.consumption_after,input.ledger.identity);eq("adoption.ledger",ad.consumption_after,input.ledger.identity);
 eq("canonical.counts",rec.counts,ad.counts);
 for(const[k,v]of Object.entries({selected:74,pass:16,rejected:9,uninvoked:49,consumed:25,unknown:0,clean_audits:85,accepted_after:1038,consumed_after_global:710}))eq("canonical.expected."+k,rec.counts[k],v);
 eq("canonical.adopted",rec.adoption_authorized,true);eq("adoption.authorized",ad.adoption_authorized,true);
 eq("selection.registry",sel.accepted_provider_registry,input.registry.identity);eq("selection.registry_count",sel.accepted_provider_count,1038);eq("selection.ledger",sel.cumulative_consumption,input.ledger.identity);eq("selection.prior_record",sel.prior_native59_record,input.canonical59.identity);
 eq("selection.count",sel.subjects.length,72);eq("selection.audits",sel.subjects.reduce((n,s)=>n+s.audits.length,0),449);eq("selection.source_bytes",sel.subjects.reduce((n,s)=>n+s.source.bytes,0),891028);
 eq("registry.count",reg.length,1038);eq("ledger.count",ledger.count,710);eq("ledger.unique",new Set(ledger.consumed_source_ids).size,710);
 sel.subjects.forEach((s,i)=>{eq("selection.subject."+i+".index",s.index,i);eq("selection.subject."+i+".path",s.relative_source,s.module.replaceAll(".","/")+".lean");ck("selection.subject."+i+".unconsumed",!ledger.consumed_source_ids.includes(s.source.git_blob));ck("selection.subject."+i+".not_accepted",!reg.some(r=>r.source.git_blob===s.source.git_blob));});
 eq("function.names",[...raw.matchAll(/^function\s+(\w+)\(/gm)].map(m=>m[1]),["reconcileOriginal60Complete","original60TextPlan","reconcileOriginal60"]);
 eq("api.functions",A.functions,["reconcileOriginal60Complete","original60TextPlan","reconcileOriginal60"]);
 eq("interface.entry",J.public_entry,"reconcileOriginal60(ctx,H)");
 eq("interface.current_count",J.expected_counts.selected,72);eq("interface.audits",J.expected_counts.ordered_audits,449);
 for(const name of ["pass","rejected","timeout","uninvoked","consumed"])eq("interface.pending."+name,J.expected_counts[name],null);
 eq("interface.actual_reconciliations",J.actual_original60_reconciliations_performed,0);
 eq("api.current_outcomes",A.current_outcomes,"ALL_72_UNKNOWN_UNTIL_EXACT_RECOVERY");eq("api.root_adoption",A.root_adoption_required,true);
 eq("interface.bounds",J.bounds,B.bounded_text);
 const guards=[
 ["raw_hash","same(H.textPin(item.raw),exact)"],
 ["parsed_raw","same(item.parsed,parsed)"],
 ["fixed_inputs","for(const [name,exact] of Object.entries(B.fixed_inputs))"],
 ["missing_pins",'if(pending.length)return held("PREPARATION_ONLY_AWAITING_EXACT_ORIGINAL_RECOVERY"'],
 ["top_level_hold",'if(findings.length)return held("HOLD_IMMUTABLE_INPUT_MISMATCH"'],
 ["custody_hold",'if(findings.length)return held("HOLD_RECOVERY_CUSTODY_BINDING_MISMATCH"'],
 ["text_hold",'if(findings.length)return held("HOLD_INCOMPLETE_OR_OVERSIZED_TEXT_EVIDENCE"'],
 ["text_identity_hold",'if(findings.length)return held("HOLD_ORIGINAL_TEXT_IDENTITY_MISMATCH"'],
 ["binding_hold",'if(findings.length)return held("HOLD_ORIGINAL_BINDING_MISMATCH"'],
 ["malformed_hold",'return held("HOLD_MALFORMED_OR_INCOMPLETE_EVIDENCE"'],
 ["manifest_exact","same(normalized.files[\"originals/RESTORE_MANIFEST.json\"].identity,expected.manifest)"],
 ["manifest_authorization","a.manifest_sha256===get(\"originals/RESTORE_MANIFEST.json\").identity.sha256"],
 ["manifest_subjects","same(ss,m.subjects)"],
 ["restore_exact","restore.status===\"EXACT_ACCEPTED_COPIES\""],
 ["restore_no_replay","restore.accepted_compiler_invocations===0&&restore.accepted_kernel_replays===0"],
 ["limits","const limits={timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}"],
 ["SDK_exact","same(sdk.modules.map(x=>x.module),[\"Std\",\"Lean\"])"],
 ["SDK_runtime","same(sdk.runtime_archive,m.runtime.archive)"],
 ["SDK_zero","sdk.compiler_invocations===0&&sdk.kernel_replays===0"],
 ["SDK_subjects",'s.imports.every(x=>x.startsWith("P196.")||x==="Std"||x==="Lean")'],
 ["runtime_no_probe","runtime.version_probe_invocations===0"],
 ["batch_partition","resultMap.size+blockedMap.size===72&&ss.every(s=>resultMap.has(s.module)!==blockedMap.has(s.module))"],
 ["ordered_results","same(b.results.map(r=>r.module),ss.filter(s=>resultMap.has(s.module)).map(s=>s.module))"],
 ["ordered_blocked","same(b.blocked.map(r=>r.module),ss.filter(s=>blockedMap.has(s.module)).map(s=>s.module))"],
 ["available_sequential",'const available=new Set([...registry.map(r=>r.module),"Std","Lean"])'],
 ["explicit_blocked","u?.status===\"UNINVOKED_MISSING_ACCEPTED_SUPPLIER\"&&u.original_invocations===0"],
 ["blocked_missing","missing.length>0&&same(u?.missing_modules,missing)"],
 ["blocked_only_record","sourceFiles.length===1&&sourceFiles[0].path===prefix+\"UNINVOKED.json\""],
 ["invoked_dependency","missing.length===0,missing"],
 ["receipt_batch","same(receipt,r)"],
 ["receipt_once","receipt?.original_invocations===1&&receipt.accepted_provider_invocations===0"],
 ["source_exact","same(src?.identity,s.source)"],
 ["source_imports","same(importLines,s.imports)"],
 ["source_audits","same(auditLines,s.literal_ordered_audits)"],
 ["source_options","same(optionLines,s.options)"],
 ["marker_target","same(marker?.target,s)"],
 ["marker_before","marker?.status===\"CONSUMED_BEFORE_PROCESS_ENTRY\"&&marker.reentry_allowed===false&&marker.unknown_outcome_requires_preservation===true"],
 ["command_exact",'const command=["/home/runner/work/_temp/native311-runtime-52850415918/lean-4.19.0-linux/bin/lean","-j","1","-o",output,s.relative_source]'],
 ["stream_stdout","same(receipt?.stdout,{bytes:stdout.identity.bytes,sha256:stdout.identity.sha256})"],
 ["stream_stderr","same(receipt?.stderr,{bytes:stderr.identity.bytes,sha256:stderr.identity.sha256})"],
 ["pass_exit","receipt.exit_code===0&&receipt.adoptable_object===true&&receipt.candidate_object?.bytes>0"],
 ["pass_stderr","stderr.raw===\"\""],
 ["pass_ordered","same(audits.map(x=>x.declaration),s.audits)"],
 ["pass_receipt_audits","same(audits,receipt.printed_axioms)"],
 ["pass_standard",'allowedAxioms=new Set(["propext","Classical.choice","Quot.sound"])'],
 ["pass_object_installed","same(installed?.object,receipt.candidate_object)&&!!object&&same(id(object),receipt.candidate_object)"],
 ["pass_object_published","!!pubByPath.get(objectPath)&&same(id(pubByPath.get(objectPath)),receipt.candidate_object)"],
 ["pass_readonly","installed?.mode===\"0444\"&&installed.accepted_provider_invocations===0"],
 ["warnings_exact","exactWarningPairs&&reviewed.length===1&&same(reviewed[0].source,s.source)&&same(reviewed[0].stdout,stdout.identity)&&same(reviewed[0].lines,residual)"],
 ["warning_inventory","reviewInputs.length===reviewPins.length&&new Set(reviewPins.map(p=>p.git_blob)).size===reviewPins.length"],
 ["warning_review_scope",'r.schema==="P196_NATIVE60_EXACT_NON_AUDIT_STDOUT_REVIEW_V1"&&r.status==="ROOT_REVIEWED_EXACT_UNUSED_VARIABLE_WARNINGS"'],
 ["warning_parser_unchanged","r.axiom_parser_or_expected_audits_changed===false"],
 ["rejected_exit",'["REJECTED","TIMEOUT"].includes(receipt.status)&&Number.isInteger(receipt.exit_code)&&receipt.adoptable_object===false'],
 ["rejected_candidate","!!failedObject&&same(id(failedObject),receipt.candidate_object)"],
 ["rejected_candidate_published","!!pubByPath.get(failedObjectPath)&&same(id(pubByPath.get(failedObjectPath)),receipt.candidate_object)"],
 ["rejected_no_install",'check("rejected.not_installed:"+i,!installedMap.has(s.module))'],
 ["outcome_qualified","const qualified=findings.length===0"],
 ["proposal_gate","proposed_registry:qualified?[...registry,...proposal]:null"],
 ["provider_gate","proposed_provider_additions:qualified?proposal:[]"],
 ["consumption_gate","consumed_source_additions:qualified?consumed:[]"],
 ["unknown_on_findings","unknown:qualified?0:72"],
 ["root_adoption","root_adoption_required:true,proposal_is_not_adoption:true"],
 ["wrapper_call","const result=reconcileOriginal60Complete(normalized,helper)"],
 ["catch_no_inference","{no_outcome_inference:true}"]
 ];
 for(const[id,fragment]of guards)ck("guard."+id,raw.includes(fragment));
 const completeCore=raw.slice(0,raw.indexOf("\nconst ORIGINAL60_BASELINE="));
 ck("warning.historical_index40_removed",!completeCore.includes("i===40"));
 ck("warning.historical_eight_line_exception_removed",!completeCore.includes("residual.length===8"));
 ck("wrapper.before_core",raw.indexOf('return held("HOLD_ORIGINAL_BINDING_MISMATCH"')<raw.indexOf("const result=reconcileOriginal60Complete(normalized,helper)"));
 ck("no_network_or_process_calls",!/\b(?:fetch|exec_command|spawn|Popen|create_blob|write_stdin|request|require)\s*\(/.test(raw));
 const requiredPrimary=["originals/RESTORE_MANIFEST.json","originals/BATCH_RECEIPT.json","originals/AUTHORIZATION.json","originals/RESTORE_RECEIPT.json","originals/RUNTIME.json","originals/OFFICIAL_SDK_IMPORTS.json","originals/CUMULATIVE_CONSUMPTION.json","originals/NATIVE60_FROZEN_SUBJECTS.json","metadata/native_run.json","metadata/native_job.json","metadata/native_job_normalized.json","metadata/original_artifact.json","metadata/recovery_activation.json","EVIDENCE_EXPORT.json","ORIGINAL_RECORD_PRESENCE.json"];
 for(const p of requiredPrimary)ck("plan.required."+p,raw.slice(raw.indexOf("function original60TextPlan")).includes(JSON.stringify(p)));
 return {schema:"P196_ORIGINAL60_RECEIPT_PREPARATION_INDEPENDENT_STATIC_CHECKS_V1",count:checks.length,checks,findings:checks.filter(x=>!x.pass),actual_original60_reconciliations:0,qualification:"Only this independent text/hash/JSON comparison was executed. Neither the reviewed helper nor its predecessor was evaluated on actual or synthetic evidence."};
}
