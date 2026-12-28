function checkNineInverse(input,U,D){
 const rows=[],check=(name,ok)=>rows.push({name,pass:!!ok}),norm=x=>x.replace(/\s+/g," ").trim(),body=k=>input.pool[input.roles[k]].body;
 check("whole_input_identities",Object.values(input.pool).every(x=>{const r=U.rawIdentity(U.utf8Encode(x.body));return r.computed_git_blob===(x.record.computed_git_blob||x.record.git_blob)&&r.bytes===x.record.bytes&&r.sha256===x.record.sha256;}));
 const src=body("source"),aud=body("audit"),d=D(src,input.theorem),scalar=D(src,"nine_inverse_scalar"),index=D(src,"reflected_index");
 check("canonical_provider_import",src.startsWith("import P196.Foundations.LychrelDigitSums\n")&&!src.includes("import P196.Direct196Nongrowth.Foundation"));
 check("full7_exact_arguments",JSON.stringify(d.args)===JSON.stringify(input.semantic_contract.arguments));
 check("original_unstrengthened_header",norm(d.header)===norm("(q : Nat→Nat) (L i : Nat) (hq : Admissible L q) (hi : i<L) (hZero : carry q L=0) (hTarget : nextColumns q L i=9)"));
 const a=D(aud.replace(/^example /m,"theorem imported_full7 "),"imported_full7");
 check("exact_full_imported_type",norm(a.type)===norm(d.type)&&a.args.length===7&&aud.includes("q L i hq hi hZero hTarget"));
 check("public_necessary_three_phase_result",norm(d.result)===norm("carry q i+backCarry q L (i+1)=1 ∧ ((q i=4 ∧ carry q (i+1)=0 ∧ backCarry q L i=0) ∨ (q i=9 ∧ carry q (i+1)=carry q i ∧ backCarry q L i=backCarry q L (i+1)) ∨ (q i=14 ∧ carry q (i+1)=1 ∧ backCarry q L i=1))"));
 check("two_bounded_scalar_helpers",Array.from(src.matchAll(/^private theorem /gm)).length===2&&scalar.args.length===11&&index.args.length===2&&norm(scalar.header).startsWith("(x l r a b : Nat)"));
 check("scalar_actual_quotient_equations",["(hx : x≤18)","(hl : l≤1)","(hr : r≤1)","(ha : a=(x+l)/10)","(hb : b=(x+r)/10)","(he : 9+10*(a+b)=2*x+l+r)"].every(x=>scalar.header.includes(x)));
 check("scalar_three_phases_and_opposite_inputs",norm(scalar.result)===norm("l+r=1 ∧ ((x=4 ∧ a=0 ∧ b=0) ∨ (x=9 ∧ a=l ∧ b=r) ∨ (x=14 ∧ a=1 ∧ b=1))"));
 check("exact_reflection_identity",norm(index.result)==="L-1-i=L-(i+1)");
 check("same_word_transition_emission_calls",d.proof.includes("folded_carry_transition q L i hi hq.2.2.2.1")&&d.proof.includes("next_column_no_overflow q L i hi hq.2.2.2.1 hZero"));
 check("actual_bounded_carry_operands",d.proof.includes("(carry_bounded q L hq.2.2.1 i (Nat.le_of_lt hi))")&&d.proof.includes("(backCarry_bounded q L (i+1) hq.2.2.1)")&&d.proof.includes("(hq.2.2.1 i hi)"));
 check("reflected_equation_transport",d.proof.includes("simpa only [backCarry,hMirror] using hTransition.2")&&d.proof.includes("simpa only [hTarget,backCarry,hMirror] using hEmission"));
 check("no_public_solver_holes_or_extra_axioms",!/(?:\bomega\b|\bsorry\b|\badmit\b|native_decide)/.test(d.proof)&&!/^\s*axiom\s/m.test(src)&&!/(?:\bsorry\b|\badmit\b|native_decide)/.test(src));
 const api=[["folded_carry_transition",5],["next_column_no_overflow",6],["carry_bounded",3],["backCarry_bounded",4]];
 check("exact_provider_arities",api.every(([n,c])=>D(body("foundation"),n).args.length===c));
 check("older_theorem_is_opposite_direction",D(body("older_opposite_direction"),"nongrowing_nine_column_outputs").header.includes("(hNine : q i=9)")&&!body("older_opposite_direction").includes("nongrowing_output_nine_inverse"));
 const first=JSON.parse(body("first"));check("first_selected_pair_retained",first.source.computed_git_blob===input.roles.source&&first.audit.computed_git_blob===input.roles.audit&&first.comparison_invocations_before_freeze===0);
 const inv=JSON.parse(body("inverse"));check("complete_creation_inverse",inv.stages.length===2&&inv.stages.every(s=>{const p=inv.bodies[s.before].body,q=inv.bodies[s.after].body,t=s.span;return p.slice(t.start,t.start+t.from.length)===t.from&&p.slice(0,t.start)+t.to+p.slice(t.start+t.from.length)===q&&q.slice(0,t.start)+t.from+q.slice(t.start+t.to.length)===p;}));
 return {status:rows.every(x=>x.pass)?"PASS_SOURCE_ONLY_UNCOMPILED":"FAIL",invocations:1,total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,native_calls:0,ancestor_or_author_replays:0};
}
