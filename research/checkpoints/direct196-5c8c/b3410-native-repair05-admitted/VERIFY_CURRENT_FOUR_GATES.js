function verifyCurrentFour(input,H){
 const {receipt:r,logs,activation,sourcePin,auditPin,sourceText,auditText,closure,publicManifest,run,targetMeta,expectedRunId,expectedHead,importedAuditPin,importedAuditText}=input;
 const checks=[];const ok=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 const eq=(a,b)=>H.canon(a)===H.canon(b),target=targetMeta.module;
 ok("Actual original successful run and exact commit",run.id===expectedRunId&&run.run_attempt===1&&run.conclusion==="success"&&run.head_sha===r.github.GITHUB_SHA&&r.github.GITHUB_SHA===expectedHead);
 ok("Actual Root activation and task",r.activation_id===activation.activation_id&&eq(r.task,activation.task)&&r.task.agentNumber===797&&r.task.owner==="bowen");
 ok("One accepted target",eq(r.target_order,[target])&&eq(r.accepted_modules,[target])&&eq(r.component_verified_prefix,[target])&&r.modules.length===1&&r.modules[0].accepted===true);
 ok("All four native gates recorded",r.p196_verification_subprocesses_started===4&&r.stages.filter(s=>s.role==="leaf").length===4);
 ok("No accepted-provider compilation or replay",r.accepted_provider_replays_started===0&&r.accepted_provider_stage_reruns_started===0&&r.accepted_source_recompilations_started===0&&r.provider_reconstruction_attempts===0&&r.provider_mathematical_credit===0);
 ok("Runtime and protected input integrity",r.runtime_inputs===1476&&r.runtime_inputs_unchanged===true&&r.final_input_integrity_errors.length===0);
 ok("Exact resource envelope",eq(r.limits,activation.limits)&&r.runner_budget_seconds===750&&r.finalization_reserve_seconds===30);
 ok("All controlled stages passed without overrun",r.stages.every(s=>s.started&&s.status==="PASS"&&s.returncode===0&&!s.timed_out&&!s.output_limit_exceeded&&!s.measured_cpu_overrun&&!s.measured_wall_overrun&&s.protected_unchanged&&eq(s.protected_before,s.protected_after)));
 ok("All selected restored accepted identities",r.restored_accepted_objects.length===activation.provider_restoration.accepted_modules&&closure.rows.length===activation.provider_restoration.accepted_modules&&r.restored_accepted_objects.every(p=>{const q=closure.rows.find(x=>x.module===p.module);return q&&p.bytes===q.raw_object.bytes&&p.sha256===q.raw_object.sha256&&p.object_git_blob===q.raw_object.git_blob&&p.provider_executed===false&&p.restored_bytes_verified===true&&p.source_identity.bytes===q.raw_source.bytes&&p.source_identity.sha256===q.raw_source.sha256&&p.source_git_blob===q.raw_source.git_blob&&eq(p.selected_record,q.selected_record)&&eq(p.original_authority,q.original_authority);}));
 const leaf=r.stages.filter(s=>s.role==="leaf");
 ok("Native gate order",eq(leaf.map(s=>s.kind),["compile","default_replay","imported_axiom_audit","full_literal_audit"]));
 ok("Strict source and literal compilation flags",[leaf[0],leaf[2],leaf[3]].every(s=>["-j1","-s65536","-DElab.async=false","-DwarningAsError=true","-DautoImplicit=false"].every(x=>s.command.includes(x))));
 ok("Default kernel replay for exactly the same module",leaf[1].command.length===2&&leaf[1].command[0].endsWith("/lean4checker")&&leaf[1].command[1]===target);
 const object=publicManifest.files.find(f=>f.role==="admitted_leaf_object"),generated=r.modules[0].compiled_object;
 ok("Generated object whole binding",object.bytes===generated.bytes&&object.sha256===generated.sha256&&object.permissions===generated.permissions);
 for(const s of leaf.slice(1)){const before=Object.entries(s.protected_before).find(([p])=>p.endsWith("/"+targetMeta.object_relative_path));ok("Same generated object protected in "+s.kind,!!before&&eq(before[1],generated)&&eq(s.protected_after[before[0]],generated));}
 for(const [kind,pin,name]of [["source",sourcePin,targetMeta.source_relative_path],["imported audit",importedAuditPin,targetMeta.imported_axiom_relative_path],["audit",auditPin,targetMeta.audit_relative_path]]){
  const d=r.downloads.find(x=>x.destination.endsWith("/source/"+name));ok("Exact reviewed "+kind+" downloaded",!!d&&d.bytes===pin.bytes&&d.sha256===pin.sha256&&d.status==="COMPLETE");
 }
 ok("Exact unchanged reviewed proof and audit source",H.fingerprint(sourceText).git_blob_sha1===sourcePin.git_blob_sha1&&H.fingerprint(auditText).git_blob_sha1===auditPin.git_blob_sha1&&H.fingerprint(importedAuditText).git_blob_sha1===importedAuditPin.git_blob_sha1);
 ok("No proof placeholder or custom axiom declarations",!/(^|\n)\s*(?:axiom|unsafe)\b/.test(sourceText+"\n"+auditText+"\n"+importedAuditText)&&!/\b(?:sorry|admit|native_decide|sorryAx)\b/.test(sourceText+"\n"+auditText+"\n"+importedAuditText));
 const queries=[];
 for(const [kind,expected,s] of [["source",targetMeta.source_queries,leaf[0]],["imported audit",targetMeta.imported_axiom_queries,leaf[2]],["audit",targetMeta.audit_queries,leaf[3]]]){
  const text=logs[s.log.path];ok(kind+" original full log binding",H.fingerprint(text).bytes===s.log.bytes&&H.fingerprint(text).sha256===s.log.sha256);
  ok(kind+" successful full ordered-query gate",s.query_status==="PASS_ALL_ORDERED_QUERIES");
  ok(kind+" no native diagnostics",!/^.*\b(?:error|warning):/m.test(text)&&!text.includes("\u0000"));
  const observed=[];for(const [,full] of expected.filter(x=>x[0]==="check")){const start=text.indexOf(full);ok(kind+" complete type "+full,start>=0&&text.indexOf(full,start+full.length)>start);observed.push({kind:"check",name:full,start});}
  const re=/^'([A-Za-z0-9_.]+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$/gm;let match;while((match=re.exec(text))!==null){const axioms=(match[2]||"").split(",").map(s=>s.trim()).filter(Boolean);ok(kind+" standard axioms "+match[1],axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a)));observed.push({kind:"axioms",name:match[1],axioms,start:match.index});}
  observed.sort((a,b)=>a.start-b.start);ok(kind+" exactly the complete expected outputs",eq(observed.map(x=>[x.kind,x.name]),expected));
  queries.push({kind,events:observed.map(({start,...x})=>x),whole_log:H.fingerprint(text)});
 }
 ok("Empty successful default replay log",logs[leaf[1].log.path]===""&&leaf[1].returncode===0);
 ok("Exact original and complete literal declaration counts",r.modules[0].source_query_count===targetMeta.source_queries.length&&r.modules[0].full_audit_query_count===targetMeta.audit_queries.length&&r.modules[0].source_query_outputs===targetMeta.source_queries.length&&r.modules[0].audit_query_outputs===targetMeta.audit_queries.length&&r.modules[0].full_literal_declarations===targetMeta.literal_declarations&&r.modules[0].imported_axiom_query_count===targetMeta.imported_axiom_queries.length&&r.modules[0].imported_axiom_query_outputs===targetMeta.imported_axiom_queries.length&&(auditText.match(/^example\s*:/gm)||[]).length===targetMeta.literal_declarations);
 const scale=23;function scaled(s){const[a,b=""]=s.split(".");return BigInt(a)*10n**BigInt(scale)+BigInt((b+"0".repeat(scale)).slice(0,scale));}
 ok("Exact lower-bound accounting addition",scaled(r.prior_accounting.selected_known_lower_bound_seconds)+scaled(r.current_runner_charge_seconds)===scaled(r.selected_known_lower_bound_seconds));
 ok("Historical unknown remainder preserved",r.all_research_seconds===null&&r.prior_consumed_seconds===null&&r.original6697_status==="FAILED_PRESERVED_EMPTYLOG_TIMEOUT"&&r.original30107_status==="UNKNOWN_NOT_REPEATED"&&r.unknown_historical_remainder==="UNQUANTIFIED");
 return {schema:"p196-root797-current-four-gate-native-intake-v1",status:"PASS_ROOT_INDEPENDENT_ACTUAL_RECEIPT_AND_OUTPUT_BINDINGS",checks,counts:{checks:checks.length,failed:0,source_queries:targetMeta.source_queries.length,audit_queries:targetMeta.audit_queries.length,leaf_stages:4,imported_axiom_queries:targetMeta.imported_axiom_queries.length,accepted_providers:activation.provider_restoration.accepted_modules},queries,object,stage_seconds:leaf.map(s=>({kind:s.kind,seconds:s.stage_elapsed_seconds})),current_charge_seconds:r.current_runner_charge_seconds,selected_new_known_lower_bound_seconds:r.selected_known_lower_bound_seconds,full_conjecture:"UNRESOLVED"};
}
