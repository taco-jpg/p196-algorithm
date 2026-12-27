function declarations(src){
 const starts=[...src.matchAll(/^(private\s+)?(theorem|lemma|def|abbrev|structure)\s+([^\s(:]+)/gm)];
 return starts.map((m,i)=>{
  const end=starts[i+1]?.index??src.length,whole=src.slice(m.index,end),k=whole.indexOf(":=");
  if(k<0)throw new Error("No declaration assignment:"+m[3]);
  return {name:m[3],kind:m[2],private:!!m[1],offset:m.index,line:src.slice(0,m.index).split("\n").length,
   header:whole.slice(0,k),body:whole.slice(k),whole};
 });
}

function verifyCaseScalarProjectionRepair(files,H){
  const checks=[],J=p=>JSON.parse(files[p]),eq=(a,b)=>H.canon(a)===H.canon(b),fp=t=>H.fingerprint(t);
  const ck=(id,ok,detail=null)=>checks.push({id,pass:!!ok,detail});
  const same=(p,q)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>p[k]===q[k]);
  const scope=J("SOURCE_SCOPE.json"),types=J("PUBLIC_TYPES.json"),delta=J("SOURCE_DELTA.json"),bindings=J("DECLARATION_BINDINGS.json");
  const sourceFile=scope.candidate_source.file,auditFile=scope.audit.file,src=files[sourceFile],audit=files[auditFile];
  const oldFile="prior/Case282f/draft/OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport.lean.txt";
  const old=files[oldFile],oldAudit=files["prior/Case282f/draft/FullTypeAudit.lean.txt"];
  const refs=J("INPUT_BINDINGS.json").whole_text_inputs;
  ck("whole_reference_count21",refs.length===21);
  ck("whole_reference_unique",new Set(refs.map(r=>r.file)).size===21);
  for(const r of refs){const p=fp(files[r.file]);for(const k of ["bytes","sha256","git_blob_sha1","mode"])ck("whole_"+r.file+"_"+k,p[k]===r[k]);}
  ck("current_source_pin",same(fp(src),scope.candidate_source)&&same(fp(src),delta.current.source));
  ck("current_audit_pin",same(fp(audit),scope.audit)&&same(fp(audit),delta.current.audit));
  ck("exact_historical_source",same(fp(old),delta.baseline.source)&&delta.baseline.commit==="282f9f6f4d76dcd70af709928f0813f8f0c4558e");
  ck("audit_whole_unchanged",audit===oldAudit&&same(fp(audit),delta.baseline.audit));
  ck("source_99899_a59c",fp(src).bytes===99899&&fp(src).sha256==="a59c938254c9f406b380db7c078a6b546ca7432f45ed928caf62da219b721ea7");
  ck("audit_13914_9bc",fp(audit).bytes===13914&&fp(audit).sha256==="9bc62dc72f641381b57726c681dbbd94d5f6d07814e5d985dda587456b58f4d9");
  const od=declarations(old),nd=declarations(src),publicName=types.endpoint.split(".").at(-1);
  ck("44_old_49_current",od.length===44&&nd.length===49);
  ck("27_explicit_operations",delta.groups.length===27&&delta.exact_groups===27);
  ck("five_insertions_only_first_operation",delta.groups[0].operation==="insert_before_public_declaration"&&delta.groups.slice(1).every(g=>g.operation==="replace_unique_within_public_proof"&&g.declaration===publicName));
  const transform=(text,g,inverse)=>{
    const a=inverse?g.after:g.before,b=inverse?g.before:g.after;
    if(g.operation==="insert_before_public_declaration"){
      ck((inverse?"inverse":"forward")+"_unique_"+g.id,text.split(a).length===2);
      return text.replace(a,b);
    }
    const d=declarations(text).find(d=>d.name===g.declaration);
    ck((inverse?"inverse":"forward")+"_unique_"+g.id,d.body.split(a).length===2);
    return text.slice(0,d.offset)+d.header+d.body.replace(a,b);
  };
  let f=old;for(const g of delta.groups){ck("before_span_pin_"+g.id,same(fp(g.before),g.before_identity));ck("after_span_pin_"+g.id,same(fp(g.after),g.after_identity));f=transform(f,g,false);}
  ck("exact_whole_forward",f===src);
  let r=src;for(const g of [...delta.groups].reverse())r=transform(r,g,true);
  ck("exact_whole_inverse",r===old);
  ck("declaration_binding_count49",bindings.rows.length===49);
  const expectedNames=["case_scalar_carry_one","case_scalar_predecessor_nineteen","case_scalar_seven_eighteenth_link","case_scalar_eight_two_cuts","case_scalar_eight_three_cuts"];
  const added=nd.filter(n=>!od.some(o=>o.name===n.name));
  ck("exact_five_new_names",eq(added.map(d=>d.name),expectedNames));
  for(const d of nd){
    const row=bindings.rows.find(x=>x.name===d.name),prior=od.find(x=>x.name===d.name);
    ck("current_header_"+d.name,!!row&&same(fp(d.header),row.current_header));
    ck("current_body_"+d.name,!!row&&same(fp(d.body),row.current_body)&&same(fp(d.whole),row.current_whole));
    if(prior){
      ck("same_existing_header_"+d.name,d.header===prior.header&&row.header_unchanged===true);
      ck("old_header_body_pins_"+d.name,same(fp(prior.header),row.historical.header)&&same(fp(prior.body),row.historical.body)&&same(fp(prior.whole),row.historical.whole));
      ck("exact_existing_non_target_body_"+d.name,d.name===publicName?d.body!==prior.body&&row.whole_unchanged===false:d.whole===prior.whole&&row.whole_unchanged===true);
    }else ck("new_helper_private_"+d.name,d.private===true&&d.kind==="theorem"&&row.classification==="new_private_scalar");
  }
  ck("42_private_43_other_bodies",od.filter(d=>d.private).length===42&&od.filter(d=>d.name!==publicName).every(d=>nd.find(n=>n.name===d.name).whole===d.whole));
  ck("SevenNineteenthRows_whole_exact",od.find(d=>d.name==="SevenNineteenthRows").whole===nd.find(d=>d.name==="SevenNineteenthRows").whole);
  const po=od.find(d=>d.name===publicName),pn=nd.find(d=>d.name===publicName);
  ck("exact_public_statement",po.header===pn.header&&pn.header==="theorem "+publicName+types.complete_source_type+" ");
  ck("source_type_metadata_full",types.complete_source_type.startsWith("\n")&&types.complete_literal_audit_type.startsWith("\n"));
  ck("literal_audit_type_present",audit.includes("example"+types.complete_literal_audit_type+" := by"));
  const historical=J("prior/Case282f/PUBLIC_TYPES.json");
  ck("old_public_type_whole_equal",types.complete_source_type===historical.complete_source_type);
  ck("old_literal_audit_type_whole_equal",types.complete_literal_audit_type===historical.complete_literal_audit_type);
  const contract=J("STATEMENT_PRESERVING_COMPATIBILITY.json");
  ck("full_17_14_five",eq([contract.original_binders,contract.original_premises,contract.original_conclusion_implications],[17,14,5])&&eq(contract.additional_public_premises,[]));
  ck("full_type_compatibility",contract.complete_source_type===types.complete_source_type&&contract.complete_literal_audit_type===types.complete_literal_audit_type);
  ck("public_proof_change_disclosed",contract.existing_public_proof_changed===true&&contract.entire_public_suffix_unchanged===false);
  ck("no_new_public_hypotheses",eq(delta.new_public_hypotheses,[])&&scope.public_contract.explicit_binders===17&&scope.public_contract.proof_premises===14&&scope.public_contract.conclusion_implications===5&&eq(scope.public_contract.new_public_premises,[]));
  const omega=s=>(s.match(/\bomega\b/g)||[]).length;
  ck("public_omega48_to0",omega(po.body)===48&&omega(pn.body)===0);
  ck("new_private_omega9",added.reduce((n,d)=>n+omega(d.body),0)===9);
  ck("helper_nat_variable_counts",eq(added.map(d=>d.header.match(/\(([^:]+) : Nat\)/)[1].trim().split(/\s+/).length),[2,2,4,3,3]));
  ck("helpers_no_rows_or_history",added.every(d=>!/\b(?:Admissible|Canonical|orbit|columnSum|nextColumns|carry)\b/.test(d.header)));
  ck("no_added_axiom_or_admission_syntax",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(added.map(d=>d.whole).join("\n")+pn.body));
  const calls=J("SCALAR_CALL_BINDINGS.json");
  ck("five_scalar_bindings",calls.lemmas.length===5);
  for(const l of calls.lemmas){const d=nd.find(d=>d.name===l.name);ck("scalar_full_"+l.name,d.header===l.header&&same(fp(d.whole),l.whole_identity)&&d.body===l.body);ck("scalar_use_"+l.name,(pn.body.match(new RegExp("\\b"+l.name+"\\b","g"))||[]).length===l.public_uses);}
  ck("scalar_actual_call_counts",eq(calls.lemmas.map(l=>l.public_uses),[3,1,1,1,1]));
  ck("original_full_conclusion_retained",pn.body.slice(0,pn.body.indexOf("  intro hUten"))===po.body.slice(0,po.body.indexOf("  intro hUten")));
  ck("direct_Q9_contradictions",pn.body.includes("(by decide : (3 : Nat) ≠ 4) (hU14.symm.trans h)")&&pn.body.includes("(by decide : (3 : Nat) ≠ 9) (hU14.symm.trans h)"));
  ck("direct_Q12_Q13_contradictions",(pn.body.match(/\(hQnine\.symm\.trans h\.1\)/g)||[]).length===2);
  ck("same_grand_frame_call",pn.body.includes("hUfour hUfive hUseven hUeight hUnine hTwo hThird hUten hU14"));
  ck("direct_W16_width",pn.body.includes("rw [hWV]\n    exact Nat.succ_le_succ hV15"));
  ck("direct_V19_width",pn.body.includes("simpa only [hLW, hWV] using hL21")&&pn.body.includes("Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)"));
  ck("direct_L22_width",pn.body.includes("rw [hLW, hWV]\n      exact Nat.succ_le_succ (Nat.succ_le_succ hV20)"));
  ck("same_P19_join",pn.body.includes("hPU 19 (Nat.lt_succ_of_le (Nat.le_of_lt h19W))")&&pn.body.includes("hP19lower rp19"));
  ck("same_Q17_cancel",pn.body.includes("hQ17seven.symm.trans hQ17eq")&&pn.body.includes("(Nat.add_left_cancel h).symm"));
  ck("same_seven_reflected_rows",pn.body.includes("tb19 (by simpa only [hT18] using re18)")&&pn.body.includes("(by simpa only [hRh18] using rh18) qe18"));
  ck("same_eight_reflected_rows",(pn.body.match(/ub19 tb19 rb19\n          \(by simpa only \[hU18, hT18\] using te18\)/g)||[]).length===2);
  ck("direct_impossible_U18_endpoints",pn.body.includes("(by decide : (2 : Nat) ≠ 3) (hU18.symm.trans h)")&&pn.body.includes("(by decide : (3 : Nat) ≠ 2) (hU18.symm.trans h)"));
  const imports=s=>[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
  ck("imports_exact",eq(imports(src),imports(old)));
  ck("audit_imports_exact",eq(imports(audit),imports(oldAudit)));
  const graph=J("EXACT_SOURCE_CLOSURE.json"),oldGraph=J("prior/Case282f/accepted_context/EXACT_SOURCE_CLOSURE.json");
  ck("60_97_5_graph",graph.accepted_inputs===59&&graph.total_nodes===60&&graph.project_edges===97&&graph.standard_edges===5);
  ck("graph_edges_unchanged",eq(graph.accepted_graph,oldGraph.accepted_graph)&&eq(graph.target_graph,oldGraph.target_graph)&&eq(graph.graph,oldGraph.graph));
  ck("target_import_graph_exact",eq(graph.target_graph[types.module],imports(src)));
  ck("59_accepted_not_60",Object.keys(graph.accepted_graph).length===59&&scope.scope.accepted_inputs===59&&scope.scope.pending_dependencies===0);
  const sr=J("reference/Case416eReview.json"),ra=J("reference/Case285558RootAuth.json");
  ck("prior_genuine_source_status",sr.status==="PASS_UNCOMPILED"&&sr.candidate.commit===delta.baseline.commit);
  ck("prior_source_audit_exact",same(fp(old),sr.source)&&same(fp(oldAudit),sr.audit));
  ck("prior_full_types_exact",sr.complete_source_type===types.complete_source_type&&sr.complete_literal_audit_type===types.complete_literal_audit_type);
  ck("prior_root_auth_join",ra.genuine.commit==="416e7f4be5e81ee4423839af5317faf8a5c1c96a"&&same(fp(files["reference/Case416eReview.json"]),ra.genuine.main));
  ck("prior_review_not_relabelled_current",contract.historical_source_authorities_are_not_current_repair_approval===true&&contract.current_genuine_source_review===null);
  const apis=J("CORE_API_BINDINGS.json");
  ck("exact_toolchain_version",apis.toolchain==="leanprover/lean4:v4.19.0"&&apis.api_count===11&&apis.apis.length===11);
  for(const a of apis.apis){const b=files[a.provider_file];ck("core_file_"+a.name,same(fp(b),a.source_binding)&&fp(b).git_blob_sha1===a.provider_git_blob_sha1);ck("core_header_"+a.name,b.includes(a.header)&&same(fp(a.header),a.header_identity));ck("core_API_used_"+a.name,pn.body.includes(a.name));}
  ck("core_license_exact",same(fp(files[apis.license.file]),apis.license));
  ck("core_sources_not_imported",imports(src).every(x=>!x.includes("reference"))&&graph.standard_API_reference_copies_are_not_new_imports===true);
  const run=J("actual_failure/run.json"),rootFailure=J("actual_failure/ROOT_FAILURE_ASSESSMENT.json"),fr=J("actual_failure/INDEPENDENT_FAILURE_REVIEW.json"),ledger=J("actual_failure/ORIGINAL_LEDGER.json"),fb=J("ACTUAL_FAILURE_BINDING.json");
  ck("actual_failure_source_head",run.source_commit==="86e15a7ed775a4e9324c935e6a8ca48d071bf9ac"&&fr.actual.head===run.source_commit&&fr.actual.run_id===52083101003&&fr.actual.job_id===161044227106);
  ck("actual_failed_source_and_audit",same(fp(old),fr.current_source)&&same(fp(audit),fr.current_literal_audit));
  ck("actual_one_compile_only",run.native_processes_started===1&&run.stages.length===1&&run.stages[0].stage==="compile"&&run.targets.length===0);
  ck("actual_timeout124",run.stages[0].returncode===124&&run.stages[0].timeout===true&&run.stages[0].seconds===1200.021442211);
  ck("actual_empty_compile_log",files["actual_failure/compile.log"]===""&&run.stages[0].log_sha256===fp("").sha256&&rootFailure.known_failure.compile_log_bytes===0);
  ck("actual_restoration_runtime_passed",run.stages[0].postcheck.restored_objects.status==="passed"&&run.stages[0].postcheck.restored_objects.count===59&&run.stages[0].postcheck.runtime.status==="passed");
  ck("actual_no_new_objects",eq(run.stages[0].postcheck.new_object_hashes,{})&&fr.outcome.new_object===null);
  ck("actual_no_old_proof_rerun",run.old_source_compilations===0&&run.old_replays===0);
  ck("actual_no_admission",fr.outcome.new_native_admissions===0&&fr.native_acceptance===false&&rootFailure.native_acceptance===false);
  ck("actual_59_restored_unchanged",run.accepted_import_count===59&&fr.outcome.accepted_inputs_before===59&&fr.outcome.accepted_inputs_after===59);
  ck("Root_log1_art0_closed",ledger.LOG.requests===1&&ledger.LOG.status==="CLOSED_COMPLETE_RESPONSE"&&ledger.ART.requests===0);
  ck("genuine_failure237_preserved",fr.verification.check_count===237&&fr.verification.failed===0&&fb.current_failure_237_suite_reexecuted===false);
  ck("no_hotspot_or_improvement_claim",fb.observed_hotspot===null&&fb.measured_runtime_improvement===null&&fr.outcome.identified_hotspot===null);
  ck("no_native_or_original_action",fb.Cap_original_requests===0&&fb.native_execution===false&&scope.originals_reacquired===false);
  ck("resource_limits_unchanged",eq(scope.resource_limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864})&&scope.resource_change===false&&delta.resource_change===false);
  ck("current_uncompiled",scope.compiled===false&&scope.current_source_review===null&&scope.current_native_acceptance===null&&scope.activated===false);
  ck("native60_native61_still_disabled",scope.old_native60_and61_disabled===true);
  const early=J("EARLY_SCOPE.json"),oldEarly=J("history/early_proof_freeze/EARLY_SCOPE.json");
  ck("early_private_count_history_preserved",oldEarly.old_private_bodies_unchanged===43&&early.old_private_bodies_unchanged===42&&early.total_unchanged_non_target_declaration_bodies===43&&early.unchanged_public_support_definitions===1);
  const comp=J("SOURCE_COMPOSITION.json");ck("authorship_disclosed",comp.author==="/root/cap_continuation"&&scope.current_source_author==="/root/cap_continuation"&&scope.current_independent_reviewer==="/root/audit_existing");
  ck("author_count_labels_exact",comp.existing_declarations.private_whole_unchanged===42&&comp.existing_declarations.whole_non_target_unchanged===43&&comp.existing_declarations.count===44);
  return {schema:1,status:checks.every(c=>c.pass)?"PASS_AUTHOR_SCALAR_PROJECTION_SOURCE_DATA_UNCOMPILED":"FAIL",check_count:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,source_sha256:fp(src).sha256,public_omega_before:48,public_omega_after:0,new_private_omega:9,source_only:true,compiled:false,native_acceptance:null,historical_suites_reexecuted:false,checks};
}
