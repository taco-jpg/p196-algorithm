function verifyUpperNineAncestorRunSource(files,H) {
 const records=[];
 const need=(name,ok)=>records.push({name,pass:!!ok});
 const read=n=>{if(typeof files[n]!=="string")throw Error("missing "+n);return files[n];};
 const data=n=>JSON.parse(read(n));
 const fp=n=>H.fingerprint(read(n));
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function binders(header) {
  let at=header.indexOf("\n"),out=[];
  while(at<header.length) {
   while(/\s/.test(header[at]||"")&&at<header.length)at++;
   if(header[at]!=="(")break;
   let end=at+1,depth=1;
   for(;end<header.length&&depth;end++){if(header[end]==="(")depth++;else if(header[end]===")")depth--;}
   if(depth)throw Error("unbalanced binder");
   const inside=header.slice(at+1,end-1),colon=inside.indexOf(":");
   if(colon<0)throw Error("binder type");
   out.push(...inside.slice(0,colon).trim().split(/\s+/));at=end;
  }
  return out;
 }
 try {
  const recipe=data("AUTHOR_DATA_INPUT_RECIPE.json");
  for(const r of recipe.inputs)need("whole_input."+r.file,equal(fp(r.file),r.binding));
  const api=data("PUBLIC_INTERFACES.json"),scope=data("SOURCE_SCOPE.json"),sup=data("SUPPLIER_BINDINGS.json");
  const copies=data("EXACT_PRIVATE_COPIES.json"),parentApi=data("reference/PARENT_INTERFACES.json");
  const parent={source:read("reference/PARENT_SOURCE.lean.txt"),audit:read("reference/PARENT_AUDIT.lean.txt"),
   api:parentApi,binders:parentApi.actual51_binders,literalBinders:parentApi.literal_binders,
   proof:read("reference/PARENT_PUBLIC_PROOF.lean.txt"),prefix:read("reference/PARENT_PREFIX.lean.txt"),
   copies:copies.copies.map(x=>({name:x.name,text:x.text}))};
  const build=new Function(read("SOURCE_BUILDER.js")+";return buildUpperNineAncestorRun;")();
  const made=build(parent,read("NEW_GENERIC_PROOFS.lean.txt"),read("ACTUAL51_NEW_PROOF.lean.txt"),api.appended_conclusion);
  const source=read(made.module+".lean"),audit=read(made.module+"Audit.lean");
  need("whole_source_reproduced",source===made.source);
  need("whole_expanded_audit_reproduced",audit===made.audit);
  need("source_identity",equal(H.fingerprint(source),api.source));
  need("audit_identity",equal(H.fingerprint(audit),api.audit));
  need("actual51_names_exact_parent",equal(api.actual51_arguments,parentApi.actual51_arguments)&&api.actual51_arguments.length===51);
  need("actual51_source_header_exact",api.actual51_binders===parentApi.actual51_binders.replace("same_u26_nine_one_nine_six_rows_ancestor_transition",made.endpoint));
  need("actual51_literal_header_exact",api.literal_binders===parentApi.literal_binders.replace("literal_same_u26_nine_one_nine_six_rows_ancestor_transition","literal_"+made.endpoint));
  need("actual51_source_telescope",equal(binders(api.actual51_binders),api.actual51_arguments));
  need("actual51_literal_telescope",equal(binders(api.literal_binders),api.actual51_arguments));
  need("full_parent_source_verbatim",api.parent_source_result_verbatim===made.parentResult&&source.includes("("+made.parentResult+") ∧"));
  need("full_parent_literal_verbatim",api.parent_expanded_literal_result_verbatim===made.literalParent&&audit.includes("("+made.literalParent+") ∧"));
  need("full_appendix_literal",api.expanded_literal_appended_conclusion===made.literalAppendix);
  need("new_appendix_expanded",!/\b(?:UpperNineState|FutureEntry|UpperMismatch|Matched)\b|\b[TRQ] U L/.test(made.literalAppendix));
  need("four_public_theorems",(source.match(/^theorem /gm)||[]).length===4);
  need("two_definitions",(source.match(/^def /gm)||[]).length===2);
  need("generic_arities",equal(api.generic_interfaces.map(g=>g.arity),[29,30,30]));
  for(let i=0;i<api.generic_interfaces.length;i++){
   const g=api.generic_interfaces[i];
   need("generic_source_header."+g.name,source.includes(g.source_header+" := by"));
   need("generic_literal_header."+g.name,audit.includes(g.literal_header+" :="));
   need("generic_source_telescope."+g.name,equal(binders(g.source_header),g.args)&&g.args.length===g.arity);
   need("generic_literal_telescope."+g.name,equal(binders(g.literal_header),g.args));
   need("generic_complete_application."+g.name,audit.includes("P196.Research."+made.module+"."+g.name+" "+g.args.join(" ")));
   need("generic_expansion."+g.name,!/\b(?:UpperNineState|FutureEntry|UpperMismatch|Matched)\b|\b[TRQ] U L/.test(g.literal_header));
  }
  need("actual_complete_application",audit.includes("P196.Research."+made.module+"."+made.endpoint+" "+api.actual51_arguments.join(" ")));
  need("source_axiom_prints",(source.match(/^#print axioms /gm)||[]).length===4);
  need("audit_axiom_prints",(audit.match(/^#print axioms /gm)||[]).length===4);
  need("source_only_status",api.status==="SOURCE_ONLY_UNCOMPILED"&&scope.status==="SOURCE_ONLY_UNCOMPILED");
  need("no_actual_premises",api.additional_actual_premises===0&&scope.new_premises===0);
  need("no_native_or_object",api.new_native_executions===0&&api.new_object===null&&scope.current_native_executions===0&&scope.current_object===null);
  need("no_placeholder_or_new_axiom",!/\bsorry\b|\badmit\b|\baxiom\s|\bunsafe\b|\bnative_decide\b/.test(source));
  need("strict_source_settings",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false"));
  need("source_import_exact",equal(source.split("\n").filter(s=>s.startsWith("import ")),["import NormalSixteenSixRowsAncestorTransition"]));
  need("source_copies_six",copies.count===6&&copies.copies.length===6);
  for(const r of copies.copies){
   need("private_copy."+r.name,equal(H.fingerprint(r.text),r.binding)&&source.split(r.text).length===2&&parent.source.split(r.text).length===2);
  }
  need("parent_source_pin",equal(fp("reference/PARENT_SOURCE.lean.txt"),sup.parent.source));
  need("parent_audit_pin",equal(fp("reference/PARENT_AUDIT.lean.txt"),sup.parent.audit));
  const native=data("CURRENT_PARENT_NATIVE_RECEIPT.json"),object=data("CURRENT_PARENT_OBJECT_READBACK.json");
  need("parent_local_threepass",native.status==="PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT"&&native.stages.length===3&&native.stages.every(s=>s.returncode===0&&s.timed_out===false));
  need("parent_native_source_join",equal(native.sources.source.binding,sup.parent.source)&&equal(native.sources.audit.binding,sup.parent.audit));
  need("parent_native_object_join",equal(native.generated_objects.NormalSixteenSixRowsAncestorTransition,object.binding)&&equal(object.binding,sup.parent.local_object));
  need("parent_three_same_objects",native.stages.every(s=>equal(s.object,object.binding)));
  need("parent_source_commit",native.source_commit===sup.parent.source_commit&&native.source_readback===sup.parent.source_readback);
  need("parent_receipt_exact",equal(fp("CURRENT_PARENT_NATIVE_RECEIPT.json"),sup.parent.local_native_report));
  need("parent_no_rerun",native.accepted_parent_stages_rerun===0&&object.native_executions===0);
  for(const [label,prefix,key] of [["phase","PHASE","phase"],["future","FUTURE_CUT","future_cut"]]){
   const n=data("reference/"+prefix+"_NATIVE_RECEIPT.json");
   need(label+".source",equal(fp("reference/"+prefix+"_SOURCE.lean.txt"),sup[key].source));
   need(label+".audit",equal(fp("reference/"+prefix+"_AUDIT.lean.txt"),sup[key].audit));
   need(label+".receipt",equal(fp("reference/"+prefix+"_NATIVE_RECEIPT.json"),sup[key].receipt));
   need(label+".threepass",n.status.startsWith("PASS_COMPILE_OFFICIAL_REPLAY")&&n.stages.length===3&&n.stages.every(s=>s.returncode===0&&s.timed_out===false));
  }
  const core=read("NEW_GENERIC_PROOFS.lean.txt");
  need("existing_phase_transfer_used",core.includes("same_upper_ancestor_phase_step A P V i"));
  need("existing_terminal_room_used",core.includes("matched_terminal_room A V (k + 1) base"));
  need("existing_future_cut_used",core.includes("NormalSixteenSixRowsFutureCut.frame_future_cuts"));
  need("existing_C1_support_used",core.includes("NormalSixteenFiveUpperFour.nine_with_next_carry_one_support"));
  need("future_frame_is_five_field",core.includes("NormalSixteenSixRowsFutureCut.Frame")&&!core.includes("have original : P196.Research.FutureNineFrame.Frame"));
  need("low_C_transported",core.includes("cuts.2.2.2.1.trans cl")&&core.includes("rhNext,nextFrame,clNext"));
  need("finite_measure",core.includes("induction n using Nat.strong_induction_on")&&core.includes("V - (k + 1) < n"));
  need("terminal_upper_contradiction",core.includes("rw [last, hGrow] at low"));
  need("future_pins_at_exit",api.generic_interfaces[2].source_header.includes("FutureEntry (Q U L) L j")&&api.appended_conclusion.includes("FutureEntry (Q U L) L j"));
  need("all_prior_states_retained",api.appended_conclusion.includes("∀ k, 39 ≤ k → k < j → UpperNineState A P U V W L k"));
  need("strict_room_at_exit",api.appended_conclusion.includes("j + 1 < V"));
  need("source_width_derived",read("ACTUAL51_NEW_PROOF.lean.txt").includes("have v42 := (current.2")&&read("ACTUAL51_NEW_PROOF.lean.txt").includes("matched_terminal_room")===false);
  need("unchanged_guarded_scope",api.appended_conclusion.includes("U 39 = 9 →")&&scope.full_six_state_closure===undefined&&api.full_six_state_closure===false);
  need("no_unconditional_reflected_C1",scope.unconditional_reflected_C_one===false);
  const delta=data("FUTURE_PIN_EXTENSION_DELTA.json");let forward=delta.future_definition+read("history/ANCESTOR_ONLY_UNCOMPILED_CORE.lean.txt");
  for(let i=0;i<delta.operations.length;i++){const o=delta.operations[i];need("future_delta_occurrences."+i,forward.split(o.before).length-1===o.count);forward=forward.split(o.before).join(o.after);}
  need("future_delta_whole_forward",forward===core);
  for(const o of [...delta.operations].reverse())forward=forward.split(o.after).join(o.before);
  need("future_delta_whole_inverse",forward===delta.future_definition+read("history/ANCESTOR_ONLY_UNCOMPILED_CORE.lean.txt"));
  need("assembly_type_error_retained",data("history/INITIAL_ASSEMBLY_TYPE_ERROR.json").native_processes===0);
  const nondup=data("NON_DUPLICATION.json");
  need("bounded_duplicate_lookup",nondup.retained_lookups.length===2&&nondup.new_broad_finite_enumeration===false);
  need("old_q_only_draft_not_imported",nondup.own_prior_nine_run.status==="SOURCE_ONLY"&&!source.includes("import NormalSixteenUpperFourNineRun"));
  need("no_old_search_rerun",scope.old_30000_state_search_rerun===false&&scope.old_source_suites_rerun===false);
 } catch(e) {records.push({name:"checker_exception",pass:false,error:String(e)});}
 return {schema:1,status:records.every(r=>r.pass)?"PASS_CURRENT_SOURCE_DATA_ONLY":"FAIL_CURRENT_SOURCE_DATA_ONLY",checks:records.length,failed:records.filter(r=>!r.pass).length,records,native_executions:0,old_suites_rerun:0,old_state_search_rerun:false,scope:"Exact new source assembly, literal interfaces, full parent retention, copy spans, saved supplier/current parent bindings; no Lean or finite-state execution."};
}