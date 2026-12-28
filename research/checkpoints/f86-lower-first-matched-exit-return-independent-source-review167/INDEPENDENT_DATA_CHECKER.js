function verifyLowerMatchedExitReturnSource(files,H) {
  const records=[];
  const check=(name,value,details)=>records.push({name,pass:value===true,...(details===undefined?{}:{details})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const fpEq=(a,b)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===b[k]);
  const norm=t=>t.replace(/\s+/g," ").trim();
  const count=(t,s)=>t.split(s).length-1;
  function type(t,name){
    const m=new RegExp("(?:^|\\n)(?:private )?theorem "+name+"(?=\\s)").exec(t);
    if(!m)throw Error("missing theorem "+name);
    const begin=m.index+m[0].length, end=t.indexOf(":=",begin),full=t.slice(begin,end).trim();
    let depth=0;
    for(let i=0;i<full.length;i++){
      const c=full[i];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;
      else if(c===":"&&depth===0)return {header:full.slice(0,i).trim(),result:full.slice(i+1).trim(),full};
    }
    throw Error("missing result "+name);
  }
  function args(header){
    const out=[];let depth=0,start=-1;
    for(let i=0;i<header.length;i++){
      const c=header[i];if("([{".includes(c)){if(depth===0)start=i+1;depth++;}
      else if(")]}".includes(c)){depth--;if(depth===0){const g=header.slice(start,i);out.push(...g.slice(0,g.indexOf(":")).trim().split(/\s+/));}}
    }return out;
  }
  function declarations(t){
    const matches=[...t.matchAll(/(?:^|\n)((?:private )?theorem ([A-Za-z0-9_]+))/g)];
    const out={};matches.forEach((m,i)=>{
      const start=m.index+(t[m.index]==="\n"?1:0),next=matches[i+1]?.index??t.length;
      let body=t.slice(start,next);const stop=/\n#print |\nend /.exec(body);if(stop)body=body.slice(0,stop.index);
      out[m[2]]=body.trim();
    });return out;
  }
  function ands(t){let d=0,s=0,out=[];for(let i=0;i<t.length;i++){const c=t[i];if("([{".includes(c))d++;else if(")]}".includes(c))d--;else if(c==="∧"&&d===0){out.push(t.slice(s,i).trim());s=i+1;}}out.push(t.slice(s).trim());return out;}
  function expand(t){return t
    .replace(/\bMatched A V (\([^)]+\)|[A-Za-z0-9_]+) ([A-Za-z0-9_]+)/g,(_,i,b)=>"(A "+i+" = "+b+" + 9 * carry A (V - "+i+") ∧ carry A ("+i+" + 1) = carry A (V - "+i+"))")
    .replace(/\bLowerMismatch A V (\([^)]+\)|[A-Za-z0-9_]+)/g,(_,i)=>"(A "+i+" = 9 ∧ carry A ("+i+" + 1) = 1 ∧ carry A (V - "+i+") = 0)")
    .replace(/\bUpperMismatch A V (\([^)]+\)|[A-Za-z0-9_]+)/g,(_,i)=>"(A "+i+" = 9 ∧ carry A ("+i+" + 1) = 0 ∧ carry A (V - "+i+") = 1)");}
  const source=files["candidate/LowerNineMatchedExitReturn.lean"],audit=files["candidate/LowerNineMatchedExitReturnAudit.lean"];
  const old=files["superseded/LowerNineMatchedExitReturn.lean"],oldAudit=files["superseded/LowerNineMatchedExitReturnAudit.lean"];
  const meta=JSON.parse(files["candidate/SOURCE_CONSTRUCTION.json"]),delta=JSON.parse(files["candidate/TACTIC_CORRECTION.json"]);
  const bindings=JSON.parse(files["evidence/IMMUTABLE_BINDINGS.json"]);
  for(const [p,f] of Object.entries(bindings.input_bindings))check("complete_input:"+p,fpEq(H.fingerprint(files[p]),f));
  check("current_source_fingerprint",fpEq(H.fingerprint(source),meta.source));
  check("current_literal_audit_fingerprint",fpEq(H.fingerprint(audit),meta.audit));
  check("source_status_uncompiled",meta.status==="SOURCE_ONLY_UNCOMPILED");
  check("no_native_execution",meta.native_executions===0);
  check("undecided",meta.P196==="UNDECIDED");
  check("source_commit",bindings.candidate.commit==="2bc1562c226bd472a621f85cf8fa8d625d440e66");
  check("whole_tree",bindings.raw.tree.sha===bindings.candidate.tree);
  check("sole_historical_readback_parent",eq(bindings.raw.parents.map(x=>x.sha),["77f664710afa3ab04bb15f85684d8a7a63c55b0f"]));
  check("exact_six_additions",bindings.delta.files.length===6&&bindings.delta.files.every(x=>x.status==="added"&&x.filename.startsWith(bindings.candidate.root+"/")));
  for(const row of bindings.delta.files){const p=row.filename.slice(bindings.candidate.root.length+1);check("git_blob:"+p,H.fingerprint(files["candidate/"+p]).git_blob_sha1===row.sha);}
  check("current_readback_sole_parent",eq(bindings.side_raw.parents.map(x=>x.sha),[bindings.candidate.commit]));
  check("current_readback_exact_one_add",bindings.side_delta.files.length===1&&bindings.side_delta.files[0].status==="added"&&bindings.side_delta.files[0].sha===H.fingerprint(files["evidence/current_author_readback.json"]).git_blob_sha1);
  for(const p of ["LowerMatchedExitReturnDraft.lean","LowerNineMatchedExitReturn.lean"]){
    const before=files["superseded/"+p],after=files["candidate/"+p],row=delta.changes.find(x=>x.path===p);
    check("one_old_block:"+p,count(before,delta.old_block)===1);
    check("one_new_block:"+p,count(after,delta.new_block)===1);
    check("forward_exact:"+p,before.replace(delta.old_block,delta.new_block)===after);
    check("inverse_exact:"+p,after.replace(delta.new_block,delta.old_block)===before);
    check("delta_preimage:"+p,fpEq(H.fingerprint(before),row.before));
    check("delta_current:"+p,fpEq(H.fingerprint(after),row.after));
  }
  check("whole_audit_unchanged",audit===oldAudit);
  check("historical_builder_not_reexecuted",files["candidate/BUILD_SOURCE.py"]===files["superseded/BUILD_SOURCE.py"]&&delta.frozen_original_build_script_preserved_unexecuted===true);
  const curDecl=declarations(source),oldDecl=declarations(old),parentDecl=declarations(files["parent/LowerNineFiniteMatchedExit.lean"]),lowerDecl=declarations(files["reference/checked_lower_successor.lean"]);
  check("seven_declarations",Object.keys(curDecl).length===7&&eq(Object.keys(curDecl),Object.keys(oldDecl)));
  for(const n of Object.keys(curDecl)){
    check("unchanged_header:"+n,type(source,n).header===type(old,n).header);
    check("unchanged_conclusion:"+n,type(source,n).result===type(old,n).result);
    if(n!=="same_lower_first_matched_exit_return")check("whole_other_declaration:"+n,curDecl[n]===oldDecl[n]);
  }
  for(const n of ["row_bit","row_high"])check("checked_parent_copy:"+n,curDecl[n]===parentDecl[n]);
  for(const n of ["row_low","row_grow"])check("checked_lower_supplier_copy:"+n,curDecl[n]===lowerDecl[n]);
  check("only_core_tactic_in_correction",!/\bby_contra\b/.test(source)&&delta.new_block.includes("by_cases innerRoom : j + 2 < V"));
  check("explicit_room_success",delta.new_block.includes("· exact innerRoom"));
  check("same_boundary_contradiction",delta.new_block.includes("have equal : j + 1 + 1 = V := by omega")&&delta.new_block.includes("rw [equal,hGrowA] at zero"));
  check("no_proof_placeholders",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(source));
  check("one_checked_parent_import",source.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import LowerNineFiniteMatchedExit");
  check("core_options",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false"));
  const names=["same_lower_first_matched_exit_return","same_u26_nine_one_fourteen_lower_matched_exit_return"];
  const ts=names.map(n=>type(source,n)),ta=names.map(n=>type(audit,"literal_"+n));
  check("metadata_names",eq(meta.public_names,names));
  for(let k=0;k<2;k++){
    check("public_argument_count:"+names[k],args(ts[k].header).length===[25,51][k]);
    check("public_argument_order:"+names[k],eq(args(ts[k].header),meta.public_arguments[k]));
    check("literal_argument_order:"+names[k],eq(args(ta[k].header),args(ts[k].header)));
    check("source_axiom_print:"+names[k],count(source,"#print axioms "+names[k])===1);
    check("literal_axiom_print:"+names[k],count(audit,"#print axioms literal_"+names[k])===1);
  }
  check("generic_literal_header",expand(ts[0].header)===ta[0].header);
  check("generic_literal_result",expand(ts[0].result)===ta[0].result);
  const pn="same_u26_nine_one_fourteen_lower_has_finite_matched_exit";
  const pt=type(files["parent/LowerNineFiniteMatchedExit.lean"],pn),pat=type(files["parent/LowerNineFiniteMatchedExitAudit.lean"],"literal_"+pn);
  const sc=ands(ts[1].result),ac=ands(ta[1].result);
  check("actual_source_header_exact_parent",ts[1].header===pt.header);
  check("actual_literal_header_exact_parent",ta[1].header===pat.header);
  check("actual_two_whole_conjuncts",sc.length===2&&ac.length===2);
  check("entire_source_parent_conclusion",sc[0]==="("+pt.result+")");
  check("entire_expanded_parent_conclusion",ac[0]==="("+pat.result+")");
  check("source_parent_conclusion_fingerprint",fpEq(H.fingerprint(pt.result),meta.entire_parent_source_conclusion));
  check("literal_parent_conclusion_fingerprint",fpEq(H.fingerprint(pat.result),meta.entire_parent_literal_conclusion));
  check("exact_new_literal_appendix",expand(sc[1])===ac[1]);
  check("new_appendix_has_no_unexpanded_phase_alias",!/\b(Matched|LowerMismatch|UpperMismatch)\b/.test(ac[1]));
  check("literal_matched_definition",norm(files["reference/ports.lean"]).includes("A i = base + 9 * carry A (V - i) ∧ carry A (i + 1) = carry A (V - i)"));
  check("literal_lower_definition",files["reference/phase.lean"].includes("A i = 9 ∧ carry A (i + 1) = 1 ∧ carry A (V - i) = 0"));
  check("literal_upper_definition",files["reference/phase.lean"].includes("A i = 9 ∧ carry A (i + 1) = 0 ∧ carry A (V - i) = 1"));
  const phase=files["reference/phase.lean"],boundary=files["reference/boundary.lean"];
  check("lower_supplier_nine_arguments",args(type(phase,"same_lower_ancestor_phase_step").header).length===9);
  check("matched_supplier_eleven_arguments",eq(args(type(phase,"same_matched_ancestor_phase_step").header),["A","P","V","i","base","hA","hi","hGrowA","hAP","hBase","hMatch"]));
  check("terminal_room_eight_arguments",eq(args(type(boundary,"matched_terminal_room").header),["A","V","i","base","hi","hA0","hGrowA","hMatch"]));
  const sn=norm(source);
  check("exact_lower_supplier_application",sn.includes("same_lower_ancestor_phase_step A P V (j - 1) hA (by omega) hGrowA hAP previous.1"));
  check("exact_matched_supplier_application",sn.includes("same_matched_ancestor_phase_step A P V j base hA room hGrowA hAP (by omega) hMatch"));
  check("exact_terminal_room_application",sn.includes("matched_terminal_room A V (j + 1) nextBase room (Nat.le_of_eq hA0) hGrowA nextMatch"));
  check("same_prior_column_from_run",sn.includes("have previous := run (j - 1) before beforeLt"));
  check("prior_lowA_projection",sn.includes("simpa only [index] using previous.1.2.1"));
  check("prior_lowP_projection",sn.includes("simpa only [index] using previous.2.2.1"));
  check("reflected_zero_from_actual_phase",sn.includes("simpa only [index] using earlier.1"));
  check("matched_value_uses_reflected_zero",sn.includes("simpa only [backA,Nat.mul_zero,Nat.add_zero] using equation"));
  check("high_index_normalization",sn.includes("simp only [Nat.add_assoc,Nat.reduceAdd] at high"));
  check("emission_uses_same_P_to_U",sn.includes("rw [hPU (j + 1) (by omega),hCurrent,hLow] at emission"));
  check("scalar_explicit_bounds",norm(curDecl.after_high_growing_output).includes("(baseBound : base ≤ 8) (pBound : p ≤ 18) (kBit : k ≤ 1) (eBit : e ≤ 1)"));
  check("scalar_exact_high_equation",curDecl.after_high_growing_output.includes("(high : k = (p + e) / 10)"));
  check("scalar_exact_emission",curDecl.after_high_growing_output.includes("(emit : u = (p + 1) % 10 + (base + 10 + k) % 10)"));
  check("scalar_three_cases",norm(type(source,"after_high_growing_output").result)==="(p ≤ 8 ∧ k = 0 ∧ u = p + base + 1) ∨ (p = 9 ∧ u = base + k) ∨ (10 ≤ p ∧ k = 1 ∧ u + 8 = p + base)");
  check("actual_matched_and_upper_retained",ts[0].result.includes("∃ nextBase, nextBase ≤ 9")&&ts[0].result.includes("UpperMismatch A V (j + 1)"));
  check("current_base_zero_not_excluded",ts[0].header.includes("(hBase : base ≤ 8)")&&!ts[0].header.includes("0 < base")&&!ts[0].result.includes("0 < base"));
  check("next_base_zero_not_excluded",!ts[0].result.includes("0 < nextBase")&&!ts[0].result.includes("1 ≤ nextBase"));
  check("lower_branch_contradiction_uses_same_low",sn.includes("rw [nextNine,afterA] at nextLow"));
  check("upper_branch_actual_p_sum",sn.includes("obtain ⟨nextUpper,pSum⟩ := upper")&&sn.includes("rw [pSum,hLow] at nextLow"));
  check("upper_branch_actual_high_row",sn.includes("have nextHigh := row_high A V (j + 1) hA room")&&sn.includes("rw [nextNine,nextBack] at nextHigh"));
  check("derived_extra_room_is_conclusion",ts[0].result.includes("j + 2 < V ∧ j + 4 < L")&&!ts[0].header.includes("j + 2 < V"));
  check("whole_parent_applied_once",count(source,"P196.Research.LowerNineFiniteMatchedExit."+pn)===1);
  check("parent_actual51_application",sn.includes("P196.Research.LowerNineFiniteMatchedExit."+pn+" "+args(pt.header).join(" ")));
  check("same_eight_guards",sn.includes("intro headNotEight pTen qEleven uSixteen qTen zero lower36 lower37")&&sn.includes("previous.2 headNotEight pTen qEleven uSixteen qTen zero lower36 lower37"));
  check("same_existential_witnesses_reused",sn.includes("obtain ⟨j,base,after,inner,bound,matchAt,pBase,uBase,backAt,lowAfter,word,run,runU⟩ :="));
  check("exact_generic25_application",sn.includes("same_lower_first_matched_exit_return A P U V W L 37 j base hA hP hWV hLW inner hA0 hGrowA hGrowP hAP hPU bound matchAt pBase lowAfter after run"));
  check("same_run_and_runU_returned",sn.includes("exact ⟨j,base,after,inner,bound,matchAt,pBase,uBase,backAt,lowAfter,word,run,runU,next⟩"));
  check("head_eight_guard_preserved",sc[1].includes("Q U L 0 ≠ 8"));
  check("no_second_descent",!sn.includes("same_lower_nine_has_finite_matched_exit")&&!sn.includes("strongRecOn")&&meta.finite_descent_reruns===0);
  check("no_new_actual_premises",meta.new_actual_premises===0&&meta.original17_composition===false);
  const pc=JSON.parse(files["evidence/parent_component.json"]),pnat=JSON.parse(files["evidence/parent_native.json"]);
  check("checked_parent_authority_commit",meta.checked_parent==="1b4a9f5dfd38c9c511437d38ab71d23c0db62dad");
  check("checked_parent_authority_readback",meta.checked_parent_readback==="0e1e838a79cdeb43728a76c8aba3b6560b7df9d1");
  check("checked_parent_source_commit",pc.source_commit==="9d49e24e59b168cf67552df19b465150d0fcac76"&&pnat.source_commit===pc.source_commit);
  check("checked_parent_receipt_pass",pc.status==="PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT"&&pnat.status===pc.status);
  check("checked_parent_three_saved_stages",pnat.stages.length===3&&eq(pnat.stages.map(x=>x.stage),["compile","official_replay","literal_audit"])&&pnat.stages.every(x=>x.returncode===0&&x.timed_out===false));
  check("checked_parent_source_body",fpEq(H.fingerprint(files["parent/LowerNineFiniteMatchedExit.lean"]),pnat.sources.source.binding));
  check("checked_parent_literal_body",fpEq(H.fingerprint(files["parent/LowerNineFiniteMatchedExitAudit.lean"]),pnat.sources.audit.binding));
  check("checked_parent_object_receipt",fpEq(pc.object,pnat.generated_objects.LowerNineFiniteMatchedExit)&&pc.object.sha256==="dc49a314803cccb584772f195272fcfdfbe79692072e9654ce46c8a8acad3d1d");
  check("checked_parent_no_canonical_admission",pc.canonical_pool_admission===false&&pc.full_original196_endpoint_compiled===false);
  check("current_source_review_only",meta.native_executions===0&&meta.original17_composition===false);
  return {schema:1,status:records.every(x=>x.pass)?"PASS":"FAIL",scope:"BOUND_CURRENT_SOURCE_LITERAL_TYPES_AND_SAVED_DEPENDENCY_DATA_ONLY",checks:records.length,passed:records.filter(x=>x.pass).length,failed:records.filter(x=>!x.pass).length,records,native_executions:0,author_suite_reruns:0,finite_enumerations:0};
}