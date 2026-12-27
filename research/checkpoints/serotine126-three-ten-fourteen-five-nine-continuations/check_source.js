function checkFiveNinePacket(I,H,assemble){
  const checks=[];
  function c(name,pass,detail){checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});}
  function pinEqual(a,b){return a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;}
  function rawType(text,name){const marker="theorem "+name;const start=text.indexOf(marker);if(start<0)throw Error("Missing theorem "+name);const a=start+marker.length,b=text.indexOf(":=",a);if(b<0)throw Error("Missing proof separator");return text.slice(a,b);}
  function examples(text){return [...text.matchAll(/^example\b/gm)].map(m=>text.slice(m.index+7,text.indexOf(":=",m.index+7)));}
  for(const [key,f]of Object.entries(I.files)){
    c("whole_file_pin:"+key,pinEqual(H(f.content),f.pin));
    const o=f.origin;
    c("actual_tree_leaf:"+key,o.entry.type==="blob"&&o.entry.sha===f.pin.git_blob&&o.entry.size===f.pin.bytes&&o.parents.length>0&&o.parents[o.parents.length-1].entry.sha===f.pin.git_blob&&o.parents.slice(0,-1).every((p,i)=>p.entry.type==="tree"&&p.entry.sha===o.parents[i+1].tree));
  }
  const M=I.metadata;
  c("actual_pair_identity",M.pair.sha===I.identity.source_commit&&M.pair.tree.sha===I.identity.source_tree);
  c("actual_pair_sole_finite_final_parent",M.pair.parents.length===1&&M.pair.parents[0].sha===I.config.parent&&M.parent.sha===I.config.parent);
  c("actual_pair_exact_two_source_additions",M.delta.length===2&&M.delta.every(d=>d.status==="added")&&new Set(M.delta.map(d=>d.path)).size===2&&[I.files.candidate_source,I.files.candidate_audit].every(f=>M.delta.some(d=>d.path===f.origin.path&&d.after.sha===f.pin.git_blob)));
  c("finite_final_sole_report_parent",M.finite_final.sha===I.config.parent&&M.finite_final.parents.length===1&&M.finite_final.parents[0].sha===M.finite_report.sha);
  const F=JSON.parse(I.files.finite_genuine.content);
  c("finite_genuine_current_source",F.reviewed_commit===I.files.finite_source.origin.commit&&F.source.sha256===I.files.finite_source.pin.sha256&&F.audit.sha256===I.files.finite_audit.pin.sha256);
  c("finite_genuine_pass_native_pending",F.status==="SOURCE_API_PASS_NATIVE_PENDING"&&F.checks_failed===0&&F.native_acceptance===false);
  const oldName="actual196_three_ten_fourteen_clock_complete_continuations";
  const oldRaw=rawType(I.files.finite_source.content,oldName);
  c("complete_finite_public_type_bound",oldRaw===I.type_extension.before_raw_type&&oldRaw===I.assembly_inputs.oldRaw);
  const fkey=Object.keys(F.raw_public_types).find(x=>x.endsWith("."+oldName));
  c("complete_finite_genuine_type_bound",F.raw_public_types[fkey]===oldRaw);
  for(const p of I.providers){
    const receipt=JSON.parse(I.files[p.acceptance_key].content),rows=receipt.accepted.filter(r=>r.module===p.module);
    c("accepted_unique_module:"+p.module,rows.length===1);
    const row=rows[0],source=I.files[p.source_key],audit=I.files[p.audit_key];
    c("accepted_exact_source_bytes:"+p.module,row.source_bytes===source.pin.bytes&&row.source_sha256===source.pin.sha256);
    c("accepted_original_identity:"+p.module,row.source_commit===receipt.identity.head&&receipt.checks_failed===0);
    c("accepted_three_original_stages:"+p.module,row.status==="STANDALONE_ACCEPTED_MODULE"&&row.stage_receipts.length===3&&row.stage_receipts.every(s=>s.status==="PASS")&&["compile","replay","audit"].every(k=>row.stage_receipts.some(s=>s.name.endsWith("-"+k))));
    const inventory=JSON.parse(I.files[p.inventory_key].content).modules.find(m=>m.module===p.module);
    c("accepted_endpoint_set:"+p.module,JSON.stringify(row.endpoints)===JSON.stringify(inventory.endpoints)&&row.explicit_imported_types===inventory.endpoints.length);
    const auditTypes=examples(audit.content);
    c("complete_supplier_audit_count:"+p.module,auditTypes.length===inventory.endpoints.length);
    inventory.endpoints.forEach((ep,i)=>{
      const raw=rawType(source.content,ep.split(".").pop());
      c("supplier_source_raw_type:"+ep,raw===inventory.raw_public_types[ep]);
      c("supplier_audit_raw_type:"+ep,auditTypes[i]===inventory.raw_expanded_types[ep]);
      c("supplier_public_audit_literal:"+ep,inventory.raw_public_types[ep]===inventory.raw_expanded_types[ep]);
    });
  }
  const W=assemble(I.assembly_inputs),source=I.files.candidate_source.content,audit=I.files.candidate_audit.content;
  c("whole_source_reassembly",W.source===source);
  c("whole_audit_reassembly",W.audit===audit);
  c("one_public_endpoint",[...source.matchAll(/^theorem /gm)].length===1);
  c("one_private_composition",[...source.matchAll(/^private theorem /gm)].length===1);
  c("no_new_scalar_definition",!/^(?:private )?def /m.test(source));
  c("no_proof_holes_or_unsupported_tactic",!/\b(?:sorry|admit|native_decide|by_contra|axiom)\b/.test(source));
  const newRaw=rawType(source,I.identity.endpoint.split(".").pop()),auditTypes=examples(audit);
  c("literal_expanded_current_type",newRaw===I.type_extension.after_raw_type&&auditTypes.length===1&&auditTypes[0]===newRaw);
  c("nine_explicit_public_callers",I.identity.callers.length===9&&audit.includes("    "+I.identity.callers.join(" ")+"\n"));
  c("source_strict_options",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false"));
  c("audit_importer_scope",audit.includes("open DecimalDigits FoldedDecimal Lychrel196"));
  c("audit_strict_options",audit.includes("set_option autoImplicit false")&&audit.includes("set_option Elab.async false")&&audit.includes("set_option linter.unusedVariables true"));
  const imports=source.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7));
  const expectedImports=["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.ThreeTenFourteenClockCompleteContinuations",...I.providers.map(p=>p.module)];
  c("exact_direct_imports",JSON.stringify(imports)===JSON.stringify(expectedImports));
  c("current_source_axiom_print",source.includes("#print axioms "+I.identity.endpoint.split(".").pop()+"\n"));
  c("current_audit_axiom_print",audit.includes("#print axioms "+I.identity.endpoint+"\n"));
  let restored=newRaw;
  for(let i=I.type_extension.frames.length-1;i>=0;i--){const f=I.type_extension.frames[i];c("unique_type_extension_frame:"+i,restored.split(f.after).length===2);restored=restored.replace(f.after,f.before);}
  c("entire_prior_type_restored",restored===oldRaw&&I.type_extension.frames.length===2);
  c("unchanged_six_eight_nine_arm",newRaw.slice(newRaw.lastIndexOf("          (u = 1 →"))===oldRaw.slice(oldRaw.lastIndexOf("          (u = 1 →")));
  c("all_four_sibling_bit_guards",["b9 = 0 → c9 = 0","b9 = 1 → c9 = 0","b9 = 0 → c9 = 1","b9 = 1 → c9 = 1"].every(s=>newRaw.includes(s)));
  c("same_sibling_row_four_calls",(W.proof.match(/\(k-6\) N9 s9 /g)||[]).length===4);
  c("same_nine_row_call",W.proof.includes("(k-6) (M-1) W s14"));
  c("same_returned_growing_row_call",W.helper_proof.includes("(k-1) L a b r"));
  c("six_accepted_public_calls",["actual196_five_nine_two_incoming_profile","actual196_five_nine_three_incoming_profile","actual196_five_nine_seven_incoming_profile","actual196_five_nine_eight_incoming_profile","actual196_five_nine_nine_incoming_profile","actual196_fourteen_four_five_selected_growth"].every(n=>source.includes("."+n)));
  c("retained_original_clock_ten",newRaw.includes("7 ≤ k ∧ 10 ≤ k"));
  c("tail_seven_original_width_eight",newRaw.includes("b9 = 0 → c9 = 1 →\n        8 ≤ W"));
  c("nine_growing_original_width_nine",W.results.ret9.includes("9 ≤ W"));
  c("nine_growing_second_bit_selected",W.results.ret9.includes("a7 = 1 ∧ 6 ≤ N7"));
  c("new_same_row_clocks",["(k-7)","(k-8)","(k-9)"].every(s=>W.results.ret9.includes(s)));
  c("retained_tail_seven_width_five_alias",W.results.tails[7].includes("N7 = 5 → b7 = 1 ∧ h7 = a7"));
  c("retained_tail_eight_width_four_alias",W.results.tails[8].includes("N7 = 4 → a7 = b7 ∧ h7 = 1"));
  c("retained_tail_eight_width_five_alias",W.results.tails[8].includes("N7 = 5 → b7 = 0 ∧ h7 = a7"));
  c("retained_tail_eight_nongrowth_center",W.results.tails[8].includes("N7 = 5 → a7 = 0"));
  c("retained_nine_nongrowth_bit_order",W.results.ret9.includes("a7 ≤ b7"));
  const O=I.ownership,ids=O.complete_pages.flatMap(p=>p.ids);
  c("complete_ownership_page_counts",O.complete_pages.length===29&&ids.length===2823&&new Set(ids).size===2823&&O.issue505_count===323&&O.issue481_count===2500);
  c("complete_r94_inventory_count",O.complete_r94_source_inventory.tree.truncated===false&&O.complete_r94_source_inventory.tree.tree.length===572);
  c("historical_supplier_ownership_retained",O.relevant_comments.some(x=>x.id===8086959716&&x.body.includes("small-tail"))&&O.relevant_comments.some(x=>x.id===8099201213&&x.body.includes("FiveNineUpperSmallIncomingProfile")));
  for(const x of O.relevant_comments)c("whole_relevant_comment:"+x.id,pinEqual(H(x.body),x.body_pin));
  c("actual_coordination_preserves_prior_body",O.coordination_exact&&O.coordination_current.body.startsWith(O.coordination_before.body)&&O.coordination_current.id===8116970680);
  c("source_status_uncompiled",I.identity.status==="SOURCE_ONLY_UNCOMPILED"&&I.qualification.current_actions.lean_compiler===false&&I.qualification.current_actions.lean_kernel===false);
  c("no_original_runtime_or_replay_action",Object.entries(I.qualification.current_actions).every(([k,v])=>k==="static_source_checks"?v===true:v===false));
  return {schema:"p196-five-nine-same-history-author-checks-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY":"BLOCKED",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,source_pin:H(source),audit_pin:H(audit),public_raw_type_pin:H(newRaw),callers:I.identity.callers,native_acceptance:false,qualification:"Static custody, literal API and source-composition checks only; no Lean parser/compiler/kernel or accepted proof replay."};
}
