function checkGrowthRefinementPacket(I,H,assemble){
 const checks=[];const c=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eqPin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const raw=(s,n)=>{const p=s.indexOf("theorem "+n);if(p<0)throw Error("Missing theorem "+n);const a=p+8+n.length,b=s.indexOf(":=",a);return s.slice(a,b);};
 const count=(s,x)=>s.split(x).length-1;
 const examples=s=>[...s.matchAll(/^example\b/gm)].map(m=>s.slice(m.index+7,s.indexOf(":=",m.index+7)));
 for(const [key,f] of Object.entries(I.files)){
  c("complete_text_pin:"+key,eqPin(H(f.content),f.pin));
  const o=f.origin,m=I.metadata.origin_commits[o.commit],ps=o.parents;
  c("actual_origin_commit:"+key,m&&m.sha===o.commit&&m.tree.sha===ps[0].tree);
  c("actual_tree_path:"+key,o.entry.type==="blob"&&o.entry.sha===f.pin.git_blob&&o.entry.size===f.pin.bytes&&ps.length>0&&ps[ps.length-1].entry.sha===f.pin.git_blob&&ps.slice(0,-1).every((p,i)=>p.entry.type==="tree"&&p.entry.sha===ps[i+1].tree));
 }
 const S=I.files.candidate_source.content,T=I.files.candidate_audit.content,M=I.metadata,E=I.contract.endpoints;
 c("actual_source_pair_identity",M.pair_metadata.sha===M.pair_commit&&M.pair_metadata.tree.sha===M.request.tree_sha);
 c("actual_source_pair_sole_genuine_parent",M.pair_metadata.parents.length===1&&M.pair_metadata.parents[0].sha===M.source_parent&&M.source_parent===I.files.clock_genuine_receipt.origin.commit);
 c("actual_exact_two_source_additions",M.pair_delta.length===2&&M.pair_delta.every(x=>x.status==="added")&&M.pair_delta.every(x=>[I.files.candidate_source.origin.path,I.files.candidate_audit.origin.path].includes(x.path)));
 c("source_audit_actual_origins",I.files.candidate_source.origin.commit===M.pair_commit&&I.files.candidate_audit.origin.commit===M.pair_commit);
 const assembled=assemble(I.assembly);c("complete_source_assembly",assembled.source===S);c("complete_audit_assembly",assembled.audit===T);
 c("exact_direct_imports",JSON.stringify(S.split("\n").filter(x=>x.startsWith("import ")))===JSON.stringify(["import P196.Foundations.LychrelDigitSums","import P196.Actual196NongrowthAdjacency.SixteenNineSmallClockCompleteProfile","import P196.Actual196NongrowthAdjacency.FiveNineNineIncomingProfile","import P196.Actual196NongrowthAdjacency.ThreeTenFourteenFiveNineContinuations"]));
 c("audit_imports_only_candidate",JSON.stringify(T.split("\n").filter(x=>x.startsWith("import ")))===JSON.stringify(["import "+I.assembly.module]));
 c("source_namespace",S.includes("namespace "+I.assembly.module+"\n")&&S.endsWith("end "+I.assembly.module+"\n"));
 for(const [key,s] of [["source",S],["audit",T]]){
  c(key+"_namespace_context",s.includes("open DecimalDigits FoldedDecimal Lychrel196\n"));
  c(key+"_strict_options",s.includes("set_option autoImplicit false\n")&&s.includes("set_option Elab.async false\n"));
  c(key+"_no_admissions_or_external_evaluation",!/\b(sorry|admit|native_decide|unsafe|by_contra)\b/.test(s));
  c(key+"_two_axiom_prints",(s.match(/^#print axioms /gm)||[]).length===2&&E.every(e=>s.includes("#print axioms "+(key==="audit"?I.assembly.module+".":"")+e.name+"\n")));
 }
 c("source_exact_two_public_theorems",(S.match(/^theorem /gm)||[]).length===2);
 c("source_exact_three_private_lemmas",(S.match(/^private theorem /gm)||[]).length===3);
 const A=examples(T);c("audit_exact_two_examples",A.length===2);
 E.forEach((e,i)=>{
  c("literal_public_type:"+e.name,raw(S,e.name)===e.raw_type);
  c("literal_expanded_audit_type:"+e.name,A[i]===e.raw_type);
  c("raw_type_pin:"+e.name,eqPin(H(e.raw_type),e.raw_type_pin));
  c("trimmed_type_pin:"+e.name,eqPin(H(e.raw_type.trim()),e.trimmed_type_pin));
  c("exact_audit_callers:"+e.name,T.includes("exact "+I.assembly.module+"."+e.name+" "+e.argument_order.join(" ")+"\n"));
 });
 c("explicit_argument_counts",E[0].argument_order.length===8&&E[1].argument_order.length===9);
 for(const a of I.interfaces){
  c("complete_called_public_type:"+a.name,raw(I.files[a.file].content,a.name)===a.raw_type);
  c("called_type_pin:"+a.name,eqPin(H(a.raw_type),a.raw_type_pin));
 }
 const X=I.type_extension;let forward=X.parent_raw_type,reverse=X.current_raw_type;
 for(const f of X.frames){c("unique_forward_frame:"+f.kind,count(forward,f.before)===1);forward=forward.replace(f.before,f.after);}
 for(const f of [...X.frames].reverse()){c("unique_inverse_frame:"+f.kind,count(reverse,f.after)===1);reverse=reverse.replace(f.after,f.before);}
 c("parent_full_literal_type",raw(I.files.parent_source.content,X.parent_name)===X.parent_raw_type);
 c("complete_type_forward",forward===E[1].raw_type);
 c("complete_type_inverse",reverse===X.parent_raw_type);
 c("exact_sixteen_added_raw_bytes",H(E[1].raw_type).bytes-H(X.parent_raw_type).bytes===16&&X.logical_conjunct_added_bytes===11&&X.formatting_added_bytes===5);
 c("one_new_b7_conjunct",count(E[1].raw_type,"b7 = 0 ∧")-count(X.parent_raw_type,"b7 = 0 ∧")===1);
 c("parent_all_canonical_fields_retained",count(E[1].raw_type,"Canonical (orbit 196")===count(X.parent_raw_type,"Canonical (orbit 196"));
 c("parent_all_column_joins_retained",count(E[1].raw_type,"∀ i : Nat")===count(X.parent_raw_type,"∀ i : Nat"));
 c("parent_all_low_and_reflected_lists_retained",count(E[1].raw_type,"carry (columnSum")===count(X.parent_raw_type,"carry (columnSum"));
 for(const [rkey,skey,mod,full] of [["accepted_sixteen_receipt","accepted_sixteen_source","SixteenNineSmallFivePredecessorProfile",1],["accepted_nine_receipt","accepted_nine_source","FiveNineNineIncomingProfile",2]]){
  const r=JSON.parse(I.files[rkey].content),m=r.accepted.find(x=>x.module==="P196.Actual196NongrowthAdjacency."+mod);
  c("saved_acceptance_module:"+mod,!!m&&m.status==="STANDALONE_ACCEPTED_MODULE"&&r.transcript_valid===true);
  c("accepted_whole_source_binding:"+mod,m&&m.source_sha256===I.files[skey].pin.sha256&&m.source_bytes===I.files[skey].pin.bytes);
  c("saved_three_stages:"+mod,m&&m.stage_receipts.length===3&&m.stage_receipts.every(x=>x.status==="PASS"));
  c("accepted_full_endpoint_count:"+mod,m&&m.explicit_imported_types===full&&m.endpoints.length===full);
 }
 const foundation=JSON.parse(I.files.foundation_acceptance.content).providers.find(x=>x.module==="P196.Foundations.LychrelDigitSums");
 c("accepted_foundation_source",foundation&&eqPin(foundation.source,I.files.foundation.pin));
 c("accepted_foundation_key_retained",foundation?.acceptance_kind==="EXISTING_ACCEPTED_KERNEL_KEY"&&foundation.accepted_key==="24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7");
 for(const [key,skey,akey,expected] of [["clock_genuine","clock_source","clock_audit",158],["parent_genuine","parent_source","parent_audit",42]]){
  const r=JSON.parse(I.files[key].content);
  c("current_genuine_status:"+key,r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.checks_passed===expected&&r.checks_failed===0&&r.native_acceptance===false);
  c("current_genuine_source_pin:"+key,r.source.sha256===I.files[skey].pin.sha256&&r.source.bytes===I.files[skey].pin.bytes);
  c("current_genuine_audit_pin:"+key,r.audit.sha256===I.files[akey].pin.sha256&&r.audit.bytes===I.files[akey].pin.bytes);
 }
 const patterns=[
 ["accepted_clock_full_call","k W 7 d hcanon hW (by decide) h0 h1 h2"],
 ["correct_delayed_reflection","(W-1)-1-2 = (W-1)-3"],
 ["upper_seven_delayed_bound","have hv3 : columnSum v W 3 ≤ 11"],
 ["upper_seven_next_bound","have ht3 : columnSum t W 3 ≤ 4"],
 ["upper_seven_saturation","have hs3 : columnSum s W 3 = 9"],
 ["upper_seven_final_saturation","have hr3 : columnSum r W 3 = 9"],
 ["same_q_actual_clock_call","actual_upper_seven_fourth_zero (k-2) (W-1) q hcanQ"],
 ["q_fourth_zero_reflected_zero","have hqHigh3zero : carry (columnSum q (W-1)) ((W-1)-3) = 0"],
 ["p_fourth_seven","have hp3 : columnSum p W 3 = 7"],
 ["p_low_fourth_zero","have hpLow4zero : carry (columnSum p W) 4 = 0"],
 ["d_fourth_lower","have hd3low : 15 ≤ columnSum d W 3"],
 ["d_fourth_upper","have hd3high : columnSum d W 3 ≤ 16"],
 ["actual_width_clock_derived","have hk3 : 3 ≤ k := by omega"],
 ["exact_accepted_selected_call","k W 1 1 d hk3 hcanon hW (by decide) (by decide) h0 hsecond hthird"],
 ["same_s14_bound","(columnSum s14 (M-1)) (M-1) hadmS14 (by omega) hscuts.2.2.2"],
 ["same_r7_join","rw [hjoinR7 3 (by omega)]"],
 ["same_r7_actual_selection","(k-7) N7 a7 b7 r7 hcanR7 hN5 ha7 hb7 hr0 hr1 hr2 hnext3"],
 ["nongrowing_branch_preserved","· exact Or.inl hng7"],
 ["all_old_growing_tail_reused","hpre7,hlow7,hhigh7,hbits.2,hrest7"]
 ];
 for(const [name,p] of patterns)c("source_boundary:"+name,S.includes(p));
 c("source_only_status",I.contract.native_acceptance===false&&I.contract.parsing_or_elaboration_claim===false);
 c("both_rejected_shortcuts_preserved",I.qualification.rejected_preliminary_sketches.length===2&&I.qualification.nonclaims.includes("No generic upper-small u<=5 exclusion."));
 c("documentary_raw_extraction_correction_preserved",I.qualification.documentary_correction.candidate_source_unchanged&&I.qualification.documentary_correction.candidate_audit_unchanged&&I.qualification.documentary_correction.old_fragment_pins[1].bytes===16225&&E[1].raw_type_pin.bytes===16230);
 c("exact_ownership_body_pin",eqPin(H(I.ownership.current_full_body),I.ownership.body_pin));
 c("existing_reservation_retained",I.ownership.comment_id===8116970680&&I.ownership.current_full_body.includes("Narrow SAME-history fourth-column continuation reserved"));
 const failed=checks.filter(x=>!x.pass);
 return{schema:"p196-five-nine-growth-refinement-author-checks-v1",status:failed.length?"BLOCKED":"SOURCE_STATIC_PASS_NATIVE_PENDING",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,qualification:"Static whole-source, type, dependency and custody checks. No Lean parsing, elaboration, kernel, scalar census or accepted proof replay."};
}
