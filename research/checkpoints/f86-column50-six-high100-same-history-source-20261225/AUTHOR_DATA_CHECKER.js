function verifySixHigh100Source(F,H){
 const C=[],c=(n,v)=>C.push({name:n,pass:!!v}),j=p=>JSON.parse(F[p]),f=p=>H.fingerprint(F[p]);
 const s=F["SixHigh100SamePredecessorExclusion.lean"],a=F["SixHigh100SamePredecessorExclusionAudit.lean"],t=j("PUBLIC_TYPES.json"),q=j("SOURCE_SCOPE.json"),p=j("PREREQUISITE_BINDINGS.json"),r=j("RECOVERY_RECEIPT.json"),d=j("HEAD_DERIVATION.json");
 c("exact_source14377",f("SixHigh100SamePredecessorExclusion.lean").bytes===14377&&f("SixHigh100SamePredecessorExclusion.lean").sha256==="07d58a43643806b957e80cb7d36f910e1c67ac59b5f304457414f698d6e97cff");
 c("exact_audit4688",f("SixHigh100SamePredecessorExclusionAudit.lean").bytes===4688&&f("SixHigh100SamePredecessorExclusionAudit.lean").sha256==="44d76f1a568912f5fe88c05810dc00fc7c2e0d54113bf4732a0470cc1884af03");
 for(const k of ["generic","actual"]){let b=s.indexOf("theorem "+t[k].endpoint),h=s.slice(b,s.indexOf(":= by",b));c(k+"_whole_header",h===t[k].complete_source_header);c(k+"_literal_header",a.includes(h.replace("theorem "+t[k].endpoint,"theorem literal_"+t[k].endpoint)+":= by"));c(k+"_audit_forward",a.includes("."+t[k].endpoint+" "+t[k].parameters.join(" ")));c(k+"_arity",t[k].parameters.length===t[k].parameter_count);}
 c("actual42_generic36",t.actual.parameter_count===42&&t.generic.parameter_count===36);
 c("internal_P0_not_premise",!t.actual.complete_source_header.includes("(hP0")&&d.body.includes("have hP0 : P 0=10 := by"));
 c("exact_head_body",s.includes(d.body)&&H.canon(H.fingerprint(d.body))===H.canon(d.complete_body_binding));
 c("actual_A_emission",d.body.includes("folded_emission_overflow A V 0 hA.1 hGrowA")&&d.body.includes("hAP 0 (Nat.zero_lt_succ V)"));
 c("same_actual_witnesses",t.actual.complete_source_header.includes("(A P U : Nat → Nat) (V W L i : Nat)")&&t.actual.complete_source_header.includes("(hA0 : A 0=9)"));
 c("old_generic_exact",f("history/generic_P_head_only/SixHigh100SamePredecessorExclusion.lean").sha256==="0d4f8874e32fdbf12a077eccffeb195800bd6006c3859b0c45c6e79d2f254b82"&&s.slice(0,s.indexOf("theorem same_actual_head_six_high100_excluded"))+"end P196.Research.SixHigh100SamePredecessorExclusion\n"===F["history/generic_P_head_only/SixHigh100SamePredecessorExclusion.lean"]);
 c("old_audit_retained",a.startsWith(F["history/generic_P_head_only/SixHigh100SamePredecessorExclusionAudit.lean"]));
 c("strict_width_before_use",s.indexOf("have hi2W : i+2<W")<s.indexOf("have ep2 := row_grow"));
 c("five_whole_private_copies",j("EXACT_PRIVATE_COPIES.json").copies.length===5&&j("EXACT_PRIVATE_COPIES.json").copies.every(x=>x.complete_span_equal_after_boundary_newline_trimming));
 c("declarations7plus2",Array.from(s.matchAll(/^private theorem /gm)).length===7&&Array.from(s.matchAll(/^theorem /gm)).length===2);
 c("no_forbidden_proof_term",!(/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(s)));
 c("imports_exact",H.canon(Array.from(s.matchAll(/^import (.+)$/gm)).map(x=>x[1]))===H.canon(p.current_imports.map(x=>x.module)));
 for(const x of p.current_imports.filter(x=>x.source_file)){c(x.module+"_source",H.canon(f(x.source_file))===H.canon(x.source));c(x.module+"_audit",H.canon(f(x.audit_file))===H.canon(x.audit));}
 c("incomplete_providers_explicit",p.current_imports.filter(x=>x.full_source_body_in_packet===false).length===2&&p.current_imports[2].complete_source_sha256===null&&p.complete_compiler_input_closure===false);
 c("no_SixFifteen_acceptance",p.current_imports[0].native_acceptance===false);
 c("ThreeTwelve_completion_retained",j("reference/ThreeTwelve/LEAN_VERIFICATION.json").data_only_postprocess_completion.additional_compile_replay_audit_processes===0);
 c("all_failure_costs_retained",j("history/scalar_omega_failure/FAILURE_ASSESSMENT.json").all_column50_seconds===518.2130373779873&&q.all_column50_native_seconds===518.2130373779873);
 c("source_only",q.source_only===true&&q.native_acceptance===false&&q.new_object===null&&q.control_approval===false&&q.new_native_execution===0);
 c("no_closure_or_invariant",q.complete_branch_closure===false&&q.uniform_state_invariant===false&&q.original196_consumer===false);
 c("recovery_qualified",r.source_or_audit_change_during_recovery===false&&r.fresh_local_read_after_outage===false&&r.new_reconstructed_draft===false);
 c("all_recipe_pins",j("AUTHOR_DATA_INPUT_RECIPE.json").inputs.every(x=>F[x.file]!==undefined&&f(x.file).sha256===x.sha256));
 const failed=C.filter(x=>!x.pass);return {schema:1,status:failed.length?"FAILED_DATA_CHECKS":"PASS_SOURCE_ONLY_DATA",checks:C,count:C.length,failed:failed.length,native_execution:0,scalar_enumerations:0,historical_suites_rerun:0,complete_compiler_closure:false,proof_or_native_approval:false};
}
