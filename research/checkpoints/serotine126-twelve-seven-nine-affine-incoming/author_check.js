
function verify(input,H){
 const source=input.source,audit=input.audit,module=input.module,checks=[];
 const check=(name,pass)=>checks.push({name,pass:!!pass});
 const names=input.names;
 check("one_foundation_import",JSON.stringify(source.match(/^import .+$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]));
 check("one_namespace",source.match(/^namespace /gm).length===1&&source.includes("namespace "+module+"\n"));
 check("one_final_namespace_end",source.match(/^end /gm).length===1&&source.endsWith("end "+module+"\n"));
 for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])check("option."+opt,source.includes("set_option "+opt+"\n"));
 check("two_public_declarations",source.match(/^theorem /gm).length===2);
 check("ten_private_declarations",source.match(/^private (?:theorem|def) /gm).length===10);
 check("no_placeholder_or_extra_axiom",!/\b(sorry|admit|native_decide|unsafe)\b/.test(source)&&!/^axiom /m.test(source));
 check("corrected_explicit_carry_helper",source.includes("have ht : carry p 1 = p 0 / 10 := by\n    simp only [carry, Nat.add_zero]"));
 check("no_old_failed_helper_body",!source.includes("have ht := (folded_carry_transition p L 0 ha.1 ha.2.2.2.1).1"));
 for(const donor of input.donors){
  check("donor."+donor.name+".whole_body_exact",source.split(donor.body).length===2);
  check("donor."+donor.name+".hash",H.pin(donor.body).sha256===donor.sha256&&H.pin(donor.body).git_blob_sha1===donor.git_blob_sha1);
 }
 check("three_new_scalar_proofs",["ng_twelve","ng_twelve_affine_second","ng_twelve_affine_third"].every(n=>source.includes("private theorem "+n+"\n")));
 check("fixed_wrap_corner_kernel_decide",source.includes("private theorem third_nine_wrap_corner :\n    NgCell 14 0 1 9 1 1 := by\n  unfold NgCell\n  decide"));
 const examples=[...audit.matchAll(/^example([\s\S]*?) :=\n  ([\s\S]*?)(?=\n\n|$)/gm)];
 check("two_complete_imported_examples",examples.length===2);
 for(let i=0;i<names.length;i++){
  const fqn=module+"."+names[i],mark="theorem "+names[i],start=source.indexOf(mark)+mark.length,end=source.indexOf(" := by",start),raw=source.slice(start,end);
  check("endpoint."+names[i]+".full_raw_type",raw===input.rawTypes[fqn]&&raw.trim()===input.types[fqn]);
  check("endpoint."+names[i]+".literal_audit_type",examples[i][1]===raw);
  check("endpoint."+names[i]+".complete_audit_call",examples[i][2].trim()===fqn+" "+input.callers[i].join(" "));
  check("endpoint."+names[i]+".source_print_inside_namespace",source.indexOf("#print axioms "+fqn)>end&&source.indexOf("#print axioms "+fqn)<source.indexOf("\nend "+module));
  check("endpoint."+names[i]+".audit_print",audit.split("#print axioms "+fqn).length===2);
 }
 check("public_c_equal_b",names.every(n=>input.types[module+"."+n].includes("c = b")));
 check("actual_positive_time_and_width_four",input.types[module+"."+names[1]].includes("(hk : 0 < k)")&&input.types[module+"."+names[1]].includes("(hW : 4 ≤ W)"));
 check("actual_width_five_derived",input.types[module+"."+names[1]].includes("c = b ∧ 5 ≤ W"));
 check("same_previous_orbit",input.types[module+"."+names[1]].includes("Canonical (orbit 196 (k-1)) a L"));
 check("same_width_and_complete_column_join",input.types[module+"."+names[1]].includes("nextWidth (columnSum a L) L = W")&&input.types[module+"."+names[1]].includes("nextColumns (columnSum a L) L i = columnSum d W i")&&input.types[module+"."+names[1]].includes("L = W"));
 check("correlated_bit_bound",input.types[module+"."+names[1]].includes("e ≤ 1 ∧ b+e ≤ 1"));
 check("two_b_zero_thirds_retained",source.includes("[6,3+5*b,9+5*e]")&&source.includes("NgCell 14 0 1 9 1 1"));
 check("actual_low_cut_witness",source.includes("refine ⟨hcb,hng,carry p 3,he,hbe,?_,?_,?_⟩"));
 check("full_reflected_cuts",input.types[module+"."+names[1]].includes("[0,0,1-b,1-b]"));
 check("no_g14_source_import",!source.includes("import P196.Actual196NongrowthAdjacency.FourteenThreeEight"));
 const failed=checks.filter(x=>!x.pass);
 return{schema:"p196-twelve-seven-nine-author-static-checks-v1",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,failures:failed,native_acceptance:false,qualification:"Executed source/API/reuse checks only; the new Lean source and both public endpoints remain independently unreviewed/native-pending."};
}
return verify;
