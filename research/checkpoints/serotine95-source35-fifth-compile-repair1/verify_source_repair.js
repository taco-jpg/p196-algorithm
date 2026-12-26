function verifySource35ProofRepair(I,pin){
 const checks=[];const ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),count=(s,t)=>s.split(t).length-1;
 const B=I.baseline,S=I.source,A=I.audit,D=I.delta,P=JSON.parse(I.prior_review),F=JSON.parse(I.saved_acceptance);
 const samePin=(t,p)=>{const h=pin(t);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===(p.git_blob||p.git_blob_sha1)};
 ck("baseline_source_exact",samePin(B,{bytes:5438,git_blob:"26d0744a8e9a421fdba3f7c3d411f4baed682b66",sha256:"3c78d8cdb02aaa4de2cd9ae948dc9b3b14a15293220d5cd67b6b5b712a4f0c55"}));
 ck("repaired_source_exact",samePin(S,{bytes:5768,git_blob:"393c8771dc3e3315d430145c53f9cdef043edf03",sha256:"8c8f758ec1243f57b83138dda48a070ad421fe391d99249ab9de9492ca870408"}));
 ck("complete_audit_original_exact",samePin(A,{bytes:1655,git_blob:"034b00aff3552f4a48111821c7c7258d539d5c74",sha256:"2258bcaf99ef039289fe780a42db2d9b55b3c771e23a33774baa962bb604caaf"}));
 ck("actual_saved_diagnostic_pin",samePin(I.diagnostic,{bytes:8816,git_blob:"918d428bda1bbfe1fc9c69d37de88911e11777c7",sha256:"34c20f71dbd7501b9ab61890698d8156bc5cdcf3b7c422f03a43e3e76d646846"}));
 ck("two_fixed_insertions",D.changes.length===2&&eq(D.changes.map(x=>x.id),["explicit_scalar_bounds","normalize_fifth_carry_indices"]));
 let forward=B;for(const d of D.changes){ck("unique_forward_"+d.id,count(forward,d.before)===1);forward=forward.replace(d.before,d.after);}
 ck("complete_forward_exact",forward===S);
 let inverse=S;for(const d of D.changes.slice().reverse()){ck("unique_inverse_"+d.id,count(inverse,d.after)===1);inverse=inverse.replace(d.after,d.before);}
 ck("complete_inverse_exact",inverse===B);
 const decls=t=>{const ms=[...t.matchAll(/^(private )?(theorem|def) (\w+)/gm)];return ms.map((m,i)=>{const start=m.index,next=i+1<ms.length?ms[i+1].index:t.indexOf("#print axioms",start);const raw=t.slice(start,next<0?t.length:next);return{name:m[3],private:!!m[1],signature:raw.slice(0,raw.indexOf(":=")),body:raw.slice(raw.indexOf(":="))};});};
 const bd=decls(B),sd=decls(S);
 ck("five_declarations_same_order",eq(bd.map(x=>[x.name,x.private]),sd.map(x=>[x.name,x.private]))&&sd.length===5);
 for(let i=0;i<bd.length;i++)ck("signature_preserved_"+bd[i].name,bd[i].signature===sd[i].signature);
 const changed=sd.filter((x,i)=>x.body!==bd[i].body).map(x=>x.name);
 ck("only_two_proof_bodies_change",eq(changed,["fifth_scalar","three_nongrowing_fifth_columns"]));
 const names=["three_nongrowing_fifth_columns","growing_parent_fifth_column"],mod="P196.Actual196NongrowthAdjacency.Source35FifthColumnConstraint",types={};
 const examples=[...A.matchAll(/^example\b/gm)].map(m=>{const b=m.index+"example".length;return A.slice(b,A.indexOf(":=",b)).trim();});
 for(let i=0;i<names.length;i++){
  const d=sd.find(x=>x.name===names[i]),full=d.signature.slice(("theorem "+names[i]).length).trim(),fqn=mod+"."+names[i];types[fqn]=full;
  ck("public_type_baseline_and_prior_"+names[i],full===P.full_public_types[fqn]&&full===P.full_expanded_types[fqn]);
  ck("public_type_full_audit_"+names[i],full===examples[i]);
  ck("type_expected_bytes_"+names[i],pin(full).bytes===[578,352][i]);
  const args=P.argument_order[fqn];ck("all_original_audit_arguments_"+names[i],A.includes(names[i]+"\n    "+args.join(" "))&&args.length===[22,16][i]);
 }
 ck("source_import_unchanged",eq([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
 ck("audit_import_unchanged",eq([...A.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[mod]));
 const opts=t=>[...t.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]);
 ck("source_options_exact",eq(opts(S),opts(B))&&eq(opts(S),["autoImplicit false","Elab.async false"]));
 ck("audit_options_exact",eq(opts(A),["autoImplicit false","Elab.async false"]));
 ck("source_prints_exact",eq([...S.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),names.map(n=>mod+"."+n)));
 ck("audit_prints_exact",eq([...A.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),names.map(n=>mod+"."+n)));
 ck("prints_still_inside_source_namespace",S.lastIndexOf("#print axioms")<S.lastIndexOf("\nend "+mod));
 const scalar=sd.find(x=>x.name==="fifth_scalar");
 for(const [v,r,h]of [["X","r","hX"],["Y","s","hY"],["Z","t","hZ"]])ck("explicit_existing_bound_use_"+h,scalar.body.includes("have "+h+"b : "+v+" ≤ 9 := Nat.le_trans (by omega : "+v+" ≤ "+v+"+"+r+") "+h));
 ck("all_scalar_hypotheses_still_named",scalar.signature.includes("(hX : X+r ≤ 9) (hY : Y+s ≤ 9) (hZ : Z+t ≤ 9)"));
 const main=sd.find(x=>x.name==="three_nongrowing_fifth_columns");
 ck("explicit_closed_index_equality",main.body.includes("have hfour : 4+1=5 := rfl"));
 ck("all_fifteen_carry_facts_normalized",main.body.includes("simp only [hfour, Nat.add_zero] at\n    hxc hr hxlow hxback hxe hyc hs hylow hyback hye hzc ht hzlow hzback hze"));
 ck("normalization_precedes_first_failed_arithmetic",main.body.indexOf("simp only [hfour")<main.body.indexOf("have hX : x 4+carry x (W-5)≤9"));
 ck("original_folded_step_calls_unchanged",["folded_step x W 4 0 0 (y 4) hx hxng hi hxl hxh hxy","folded_step y W 4 1 0 (z 4) hy hyng hi hyl hyh hyz","folded_step z W 4 0 0 (2+9*e) hz hzng hi hzl hzh hzq"].every(x=>main.body.includes(x)&&B.includes(x)));
 ck("all_eight_arithmetic_conclusions_unchanged",["have hX : x 4+carry x (W-5)≤9","have hY : y 4+carry y (W-5)≤9","have hZ : z 4+carry z (W-5)≤9","have hxc0 : carry x 5=0","have hzc0 : carry z 5=0","have hXY : y 4=2*x 4+carry x (W-5)","have hYZ : z 4+10*carry y 5=2*y 4+1+carry y (W-5)","have hZQ : 2*z 4+carry z (W-5)=2+9*e"].every(x=>main.body.includes(x)&&B.includes(x)));
 ck("actual_diagnostic_has_three_unused_parameters",["hX","hY","hZ"].every(n=>I.diagnostic.includes("error: unused variable `"+n+"`")));
 ck("actual_diagnostic_has_eight_omega_sites",[89,90,91,92,93,94,95,96].every(n=>I.diagnostic.includes(".lean:"+n+":")));
 ck("diagnostic_exposes_original_index_mismatch",I.diagnostic.includes("carry x (W - (4 + 1))")&&I.diagnostic.includes("carry x (W - 5)"));
 ck("saved_partition_preserved",eq(F.partition,{accepted:["NineFourteenOneElevenIncomingProfile"],failed:["Source35FifthColumnConstraint"],unattempted:["NineTwoSevenAffineIncomingProfile"]}));
 ck("original_failed_source_not_accepted",F.full_cohort_native_acceptance===false&&F.accepted_module_count===1&&F.failed_stages[0].module===mod&&F.failed_stages[0].returncode===1);
 ck("error_recovery_sorryAx_not_accepted",I.diagnostic.includes("sorryAx")&&I.failure_binding.Source35_object_accepted===false&&I.failure_binding.error_recovery_sorryAx_is_not_acceptance===true);
 ck("prior_genuine_review_authenticated",samePin(I.prior_review,{bytes:23332,git_blob:"fd247dfa28b0b814584baba97a7dbe75858a22ad",sha256:"a48afe5ed3503587ec8ca97c65025c4179a438f6d6bae70d177d4152e31f2ed8"})&&P.reviewed_commit==="dfc4ee2838d074f3add068d1959e501ae50c076e"&&P.status==="SOURCE_API_PASS_NATIVE_PENDING");
 for(const [n,t]of [["source",S],["audit",A]]){const code=t.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");ck(n+"_no_holes_axioms_unsafe_execution",!/\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b|#(?:eval|reduce)|run_tac/.test(code));ck(n+"_no_suppression_or_cap_change",!/linter\.|warningAsError|maxRecDepth|maxHeartbeats/.test(code));}
 ck("accepted_NineOne_excluded_from_source",!S.includes("import P196.Actual196NongrowthAdjacency.NineFourteenOneElevenIncomingProfile"));
 ck("growing_guard_and_original_attachment_limits_preserved",S.includes("(hL : 5 ≤ L)")&&S.includes("This file does not prove original caller attachment."));
 const fail=checks.filter(x=>!x.pass);return{schema:"p196-source35-fifth-repair-author-checks-v1",status:fail.length?"BLOCKED":"SOURCE_ONLY_NATIVE_PENDING",checks_passed:checks.length-fail.length,checks_failed:fail.length,checks,blockers:fail,full_public_types:types,full_expanded_types:types,full_expanded_audit_matches_public_type_byte_for_byte:true,raw_source_audit_types_equal:false,source_native_acceptance:false,Lean_invocations:0,original_endpoint_calls:0};
}
