
function reviewDeclaration39Source(input,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>H.canon(a)===H.canon(b),F=input.files;
 const p="draft/OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport.lean.txt",source=F[p],audit=F["draft/FullTypeAudit.lean.txt"],D=JSON.parse(F["SOURCE_DELTA.json"]),P=JSON.parse(F["PUBLIC_TYPES.json"]),old=input.previous_source,oldAudit=input.previous_audit,prior=JSON.parse(input.previous_source_review),op=D.operations[0];
 const fingerprint=(s,p)=>{const f=H.fingerprint(s);return["bytes","sha256","git_blob_sha1","mode"].every(k=>p[k]===undefined||p[k]===f[k]);};
 add("source.current_literal_pin",H.fingerprint(source).bytes===108056&&H.fingerprint(source).sha256==="4f01afbbb49088c0fa40beec8dce2210f2bb2ce03767446dc199e3d0a7eb914a"&&H.fingerprint(source).git_blob_sha1==="a9f943664c17427acce8fb79efd85f43d78d3afc");
 add("source.failed_previous_pin",H.fingerprint(old).bytes===107372&&H.fingerprint(old).sha256==="83ed632e6fa53f48a5e11b026f649c44257f6c7a4c6e59e746a3372b924bf8c7");
 add("audit.exact_failed_and_reviewed",audit===oldAudit&&H.fingerprint(audit).bytes===13914&&H.fingerprint(audit).sha256==="9bc62dc72f641381b57726c681dbbd94d5f6d07814e5d985dda587456b58f4d9");
 add("delta.one_whole_private_declaration",D.operations.length===1&&op.declaration==="future_eighteen_eighteen_scalar"&&old.split(op.before).length===2&&source.split(op.after).length===2);
 add("delta.forward_and_inverse",old.replace(op.before,op.after)===source&&source.replace(op.after,op.before)===old);
 add("delta.before_after_pins",fingerprint(op.before,op.before_pin)&&fingerprint(op.after,op.after_pin)&&fingerprint(source,D.current_source)&&fingerprint(old,D.original_source)&&fingerprint(audit,D.unchanged_audit));
 add("delta.private_header_exact",op.before.slice(0,op.before.indexOf(":="))===op.after.slice(0,op.after.indexOf(":="))&&D.exact_private_header===true);
 add("delta.only_body_no_scope_change",D.unchanged_other_declarations===48&&D.unchanged_physical_markers===50&&D.unchanged_public_statement_and_proof===true&&D.resources_changed===false&&D.performance_measured===false);
 const markers=s=>[...s.matchAll(/^#eval do\n  let h ← IO\.FS\.Handle\.mk "\/dev\/stdout" \.append\n  h\.putStr "(P196_CASE59_DECLARATION_PROGRESS [^"\n]*)"\n  h\.flush\n/gm)].map(m=>({index:m.index,end:m.index+m[0].length,command:m[0],message:JSON.parse('"'+m[1]+'"')}));
 const a=markers(old),b=markers(source);add("markers.fifty_exact_physical_commands",a.length===50&&b.length===50&&a.every((r,i)=>r.command===b[i].command));
 add("source.preamble_exact",old.slice(0,a[0].index)===source.slice(0,b[0].index));
 for(let i=0;i<49;i++){
  const x=old.slice(a[i].end,a[i+1].index),y=source.slice(b[i].end,b[i+1].index),hx=x.indexOf(":="),hy=y.indexOf(":=");
  add("declaration.same_header."+String(i+1).padStart(2,"0"),hx>=0&&hy>=0&&x.slice(0,hx)===y.slice(0,hy));
  add("declaration.exact_body_scope."+String(i+1).padStart(2,"0"),i===38?x==="\n"+op.before+"\n"&&y==="\n"+op.after+"\n":x===y);
 }
 add("source.final_axiom_command_tail_exact",old.slice(a[49].end)===source.slice(b[49].end));
 add("source.exact_imports_and_options",same(source.match(/^import .+$/gm),old.match(/^import .+$/gm))&&same(source.match(/^set_option .+$/gm),old.match(/^set_option .+$/gm)));
 add("source.no_new_trust_escape",!/\b(?:sorry|admit|axiom)\b/.test(op.after)&&!/\b(?:native_decide|unsafe|implemented_by)\b/.test(op.after));
 add("source.no_new_external_tactic",!/\bby_contra\b/.test(op.after)&&["have hYupper","by_cases h : y ≤ 14","have hE : e = 1","have hFzero : f = 0","have hZsmall : z ≤ 9","have hZlower : 11 ≤ z","have hNot12","have hNot13","rcases qd with qd | qd"].every(x=>op.after.includes(x)));
 add("public.original_17_14_5",P.explicit_arguments===17&&P.proof_premises===14&&P.conclusion_implications===5&&same(P.additional_public_premises,[]));
 add("public.full_source_type_retained",source.includes(P.literal_type)&&P.literal_type===prior.complete_source_type&&P.literal_type===prior.full_type&&P.literal_type_sha256===H.fingerprint(P.literal_type).sha256);
 add("public.full_literal_audit_retained",audit.includes(P.audit_literal_type)&&P.audit_literal_type===prior.complete_literal_audit_type&&P.audit_literal_type===prior.full_literal_type&&P.audit_literal_type_sha256===H.fingerprint(P.audit_literal_type).sha256);
 add("public.telescope_exact",P.public_telescope===prior.public_telescope&&source.includes(P.public_telescope)&&audit.includes(P.public_telescope));
 add("public.module_endpoint_exact",P.module===prior.module&&P.endpoint===prior.endpoint&&P.source_sha256===H.fingerprint(source).sha256&&P.audit_sha256===H.fingerprint(audit).sha256&&P.native_acceptance===null);
 add("prior.source_authority_exact",prior.status==="PASS_UNCOMPILED"&&prior.candidate.commit==="9eb31e62412a27013a7d6c1e2bf929142ac632c5"&&prior.original_binders===17&&prior.original_premises===14&&prior.conclusion_implications===5&&fingerprint(old,prior.source)&&fingerprint(audit,prior.audit));
 const failure=JSON.parse(input.failure_assessment),failureReview=JSON.parse(input.failure_review);
 add("actual.failure_boundary_retained",failure.actual.head==="3efac5a7ebb9542ead0e87fa76a442df3d0dd244"&&failure.actual.run_id===52106846824&&failure.actual.job_id===161120505044&&failure.compile.returncode===124&&failure.compile.timeout===true&&failure.compile.marker_count===39&&failure.compile.last_marker===a[38].message.trimEnd());
 add("actual.genuine_failure_review_retained",failureReview.status==="PASS_INDEPENDENT_DIAGNOSTIC_FAILURE_DATA_NO_NATIVE_ACCEPTANCE"&&failureReview.verification.check_count===249&&failureReview.verification.failed===0&&failureReview.native_acceptance===false&&failureReview.observed.last_marker===a[38].message.trimEnd());
 add("marker39.target_matches_actual_boundary",a[38].message==="P196_CASE59_DECLARATION_PROGRESS BEGIN 39 future_eighteen_eighteen_scalar\n"&&b[38].message===a[38].message);
 const early=JSON.parse(F["AUTHOR_EARLY_CHECKS.json"]);add("early.saved_structural_report",early.failed===0&&early.check_count===152&&early.lean_execution===false&&early.performance_measured===false);
 const failed=checks.filter(x=>!x.pass);return{schema:1,status:failed.length?"FAIL_CURRENT_DECLARATION39_SOURCE_DATA":"PASS_CURRENT_DECLARATION39_SOURCE_DATA_UNCOMPILED",check_count:checks.length,failed:failed.length,checks,compilation:false,performance_measured:false,native_acceptance:false};
}

function reviewCompleteDeclaration39(input,H){
 const result=reviewDeclaration39Source(input,H),checks=result.checks,add=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>H.canon(a)===H.canon(b),F=input.files,J=p=>JSON.parse(F[p]);
 const rows=input.current_packet.tree.filter(x=>x.type==="blob"),M=J("SOURCE_MANIFEST.json"),scope=J("SOURCE_SCOPE.json"),claim=J("ACTUAL_SOURCE_CLAIM.json"),G=J("EXACT_SOURCE_CLOSURE.json"),T=J("PUBLIC_TYPES.json"),D=J("SOURCE_DELTA.json");
 add("current.exact_candidate_parent",input.current_raw.sha==="cbc0e5f16bcdbdf4ecae4a09042dcf630aba67f4"&&input.current_raw.tree.sha==="a0815098dae27e896e61cc09b21cf9b2f529d728"&&same(input.current_raw.parents.map(x=>x.sha),["e8c3a4a76234398fc7c0925f77b1818a80f52e1b"]));
 add("current.complete94",input.current_packet.sha==="726454f2941ca646b51a99da2bf033442a28adda"&&!input.current_packet.truncated&&rows.length===94&&rows.reduce((s,x)=>s+x.size,0)===1934800&&Object.keys(F).length===94);
 add("manifest.complete93_plus_self",M.files.length===93&&same(M.excluded,["SOURCE_MANIFEST.json"])&&new Set(M.files.map(x=>x.path)).size===93&&rows.every(x=>x.path==="SOURCE_MANIFEST.json"||M.files.some(r=>r.path===x.path)));
 for(const r of rows){const p=H.fingerprint(F[r.path]),m=M.files.find(x=>x.path===r.path);add("whole_current_manifest_and_Git."+r.path,p.bytes===r.size&&p.git_blob_sha1===r.sha&&p.mode===r.mode&&(r.path==="SOURCE_MANIFEST.json"||m&&["bytes","sha256","git_blob_sha1","mode"].every(k=>m[k]===p[k])));}
 add("current.exact88_add1_metadata",input.current_normal.files.length===89&&input.current_normal.files.filter(x=>x.status==="added").length===88&&input.current_normal.files.filter(x=>x.status==="modified").length===1&&input.current_normal.files.every(x=>x.filename.startsWith(input.candidate_root+"/")&&rows.find(r=>r.path===x.filename.slice(input.candidate_root.length+1))?.sha===x.sha)&&(input.current_normal.files.find(x=>x.status==="modified")||{}).filename===input.candidate_root+"/SOURCE_SCOPE.json");
 add("history.early_scope_exact",F["history/early_SOURCE_SCOPE.json"]===input.early_scope);
 add("scope.exact59_60_97_5",same(scope.scope,{accepted_modules:59,closure_nodes:60,endpoints:1,maximum_native_stages:3,new_modules:1,project_edges:97,std_edges:5})&&scope.status==="COMPLETE_SOURCE_ONLY_UNCOMPILED"&&scope.native_execution===false&&scope.native_acceptance===null&&scope.performance_measured===false&&scope.public_proof_changed===false&&scope.entire_public_suffix_unchanged===true);
 add("scope.frozen_actual_source_claim",same(scope.source_claim,claim)&&claim.taskId==="p196-r64-eighteenth-case-declaration39-isolated-arithmetic-source"&&claim.agentNumber===64&&claim.owner==="bowen"&&claim.fence===1&&claim.updatedAt===1798374683033&&claim.expiresAt===1798375583033&&claim.status==="active"&&claim.resultEventId===null);
 add("scope.resources_and_logging_exact",same(scope.resources,{cpu_seconds:300,wall_seconds:300,memory_bytes:8589934592,cpus:1,stack_bytes:67108864})&&F["LOGGING_REQUIREMENTS.json"]===F["prior/diagnostic_source/LOGGING_REQUIREMENTS.json"]);
 add("closure.exact_prior_snapshot",F["EXACT_SOURCE_CLOSURE.json"]===F["prior/diagnostic_source/EXACT_SOURCE_CLOSURE.json"]&&Object.keys(G.graph).length===60&&Object.keys(G.accepted_graph).length===59&&Object.values(G.graph).flat().filter(x=>x!=="Std").length===97&&Object.values(G.graph).flat().filter(x=>x==="Std").length===5);
 const A=JSON.parse(input.accepted_manifest),B=J("ACCEPTED_CONTEXT_BINDING.json");
 add("accepted59.exact_manifest",A.imports.length===59&&B.accepted_inputs===59&&B.provider_objects_changed===false&&B.provider_records_changed===false&&["bytes","sha256","git_blob_sha1","mode"].every(k=>H.fingerprint(input.accepted_manifest)[k]===B.manifest[k])&&A.imports.every(r=>same(G.accepted_graph[r.module],r.imports)));
 const C=J("STATEMENT_PRESERVING_COMPATIBILITY.json");
 add("compatibility.full_contract",C.source_type===T.literal_type&&C.audit_type===T.audit_literal_type&&C.public_telescope===T.public_telescope&&C.original_binders===17&&C.original_premises===14&&C.original_conclusion_implications===5&&same(C.additional_public_premises,[]));
 add("compatibility.exact_private_only",C.full_public_proof_unchanged===true&&C.full_public_statement_unchanged===true&&C.private_header_unchanged===true&&C.existing_headers===49&&C.unchanged_other_declarations===48&&C.physical_markers_unchanged===true&&C.private_body_changed==="future_eighteen_eighteen_scalar"&&C.native_acceptance===null);

 const expected={"upper.e":["_hy","_hu","he","h"],"upper.f":["hlimit","hE"],"upper.z_small":["hf","hFzero"],"upper.z_large":["_hy","_hu","hz","h"],"upper.contradiction":["hZsmall","hZlower"],"not12.z":["_hu","hz"],"not12.contradiction":["_hu","_hv","hd","hZ"],"not13.z":["_hu","hz"],"not13.contradiction":["_hu","_hv","hd","hZ"],"final.outer":["_hqlo","_hqhi","_hr","hy","hYupper","hNot12","hNot13"],"final.q_div":["_hqlo","_hqhi"],"final.qr_div":["_hqlo","_hqhi","_hr"],"final.four_cases":["_hqlo","_hqhi","_hr","hy","hYupper","hNot12","hNot13","qd","qh"]},contexts=J("ARITHMETIC_CONTEXTS.json");
 add("contexts.exact13_unexecuted",contexts.scopes.length===13&&contexts.Lean_execution===false&&contexts.performance_measured===false);
 for(const[id,v]of Object.entries(expected)){const c=contexts.scopes.find(x=>x.id===id);add("contexts.sufficient_retained."+id,c&&same(c.retained,v)&&same(c.available.filter(x=>!c.cleared.includes(x)).sort(),v.slice().sort())&&(c.clear_line===null||D.operations[0].after.split("\n").includes(c.clear_line)));}
 const authorities=J("PRIOR_AUTHORITIES.json"),known={"prior/diagnostic_source":{commit:"9eb31e62412a27013a7d6c1e2bf929142ac632c5",tree:"058d3857cbd6d0603a8efe5d09f2eb134905daa8",count:22},"prior/diagnostic_source_review":{commit:"f67eb39d839c802adcfcabcd2a38657a29848604",tree:"705890a0ac56187c6fda23e2446f753e7876e7fd",count:41}};
 add("authority.complete63_grafts",authorities.grafts.length===2&&authorities.grafts.reduce((s,x)=>s+x.rows.length,0)===63);
 for(const g of authorities.grafts){const e=known[g.prefix],r=rows.filter(x=>x.path.startsWith(g.prefix+"/")).map(x=>({path:x.path.slice(g.prefix.length+1),mode:x.mode,bytes:x.size,git_blob_sha1:x.sha}));add("authority.actual_graft."+g.prefix,e&&g.commit===e.commit&&g.packet_tree===e.tree&&g.rows.length===e.count&&r.length===e.count&&H.buildGitTree(r,H).sha===e.tree);}
 add("authority.genuine_prior_main",F["prior/diagnostic_source_review/INDEPENDENT_SOURCE_REVIEW.json"]===input.previous_source_review);
 add("authority.Root_edca_exact",H.fingerprint(F["prior/ROOT_SOURCE_AUTHENTICATION.json"]).git_blob_sha1==="c493c12d9484a29ca22585ab67ba903193a16471");
 add("failure.original_assessment_exact",F["original_failure/FAILURE_ASSESSMENT.json"]===input.failure_assessment);
 const author=JSON.parse(input.author_reproduced),final=J("FINAL_STATUS.json"),composition=J("SOURCE_COMPOSITION.json");
 add("author.current516_whole_report_exact",input.author_reproduced===F["AUTHOR_DATA_CHECKS.json"]&&author.check_count===516&&author.failed===0&&author.historical_suites_rerun===0&&J("AUTHOR_DATA_INPUT_RECIPE.json").rows.length===90);
 add("status.uncompiled",final.compiled===false&&final.native_acceptance===null&&final.independent_source_review===null&&final.performance_measured===false&&final.source_and_audit_unchanged_since_early===true);
 add("status.failure_review_separate",final.later_independent_failure_review.commit==="6ce16908d912dbb7a3b3b3e0e1b35cb0d632da4c"&&final.later_independent_failure_review.checks_reported===249);
 add("performance.no_hotspot_or_speedup_claim",composition.compiled===false&&composition.measured_improvement===null&&composition.proof_diagnostic_basis.internal_tactic_hotspot===null&&composition.new_private_helpers===0&&same(composition.new_imports,[])&&same(composition.existing_API_changes,[]));
 add("readback.whole_source_report",H.fingerprint(input.author_readback).sha256==="a181049102a7c2fee5925e322c01326c9c1a56ac507e8c46cc5c870b849c6996");
 const failed=checks.filter(x=>!x.pass);
 return {schema:1,status:failed.length?"FAIL_CURRENT_DECLARATION39_SOURCE_DATA":"PASS_CURRENT_DECLARATION39_SOURCE_DATA_UNCOMPILED",check_count:checks.length,failed:failed.length,checks,candidate:"cbc0e5f16bcdbdf4ecae4a09042dcf630aba67f4",author_current_checks:516,historical_suites_rerun:0,Lean_executions:0,model_executions:0,controller_executions:0,native_executions:0,decoder_executions:0,original_provider_requests:0,compiled:false,native_acceptance:false,performance_measured:false};
}
reviewCompleteDeclaration39;
