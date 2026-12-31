function runChecks(I,H) {
  const A=Function(I.helpers.api+";return {decl,publicExample,binderArgs,balanced,combine};")();
  const R=Function(I.helpers.reader+";return {topBoundary};")();
  const E=Function(I.helpers.assertions+";return {assertionBlocks};")();
  const rows=[];
  const check=(name,pass)=>rows.push({name,pass:!!pass});
  const ident=(name,v)=>{
    const got=H.ident(v.body);
    for(const f of ["bytes","sha256","git_blob"])check(name+"."+f,got[f]===v.identity[f]);
  };
  for(const [name,v] of Object.entries(I.files))ident(name,v);
  for(const [name,v] of Object.entries(I.owners))ident("owner."+name,v);
  ident("parent.source",I.parents.source);ident("parent.audit",I.parents.audit);
  const at=p=>I.files[p].body;
  const s=at("sources/P196/Actual196TwoFourteenSuppliedFourthSixColumns.lean");
  const pub=at("audits/FourthSixPublicFull1_28.lean");
  const ports=at("audits/FiveTwelvePortsFull1_6.lean");
  const imported=at("audits/FourthSixImportedFull22_123.lean");
  const full=at("audits/FourthSixFull23_151.lean");
  const api=JSON.parse(at("FULL_API.json"));
  const inv=JSON.parse(at("EXACT_ADDITIVE_INVERSE.json"));
  const endpoint=api.public_theorems[0];
  check("sole_direct_import",JSON.stringify([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===
    JSON.stringify(["P196.Actual196TwoFourteenSuppliedSixColumns"]));
  check("public_28_inputs",endpoint.arity===28&&A.binderArgs(endpoint.binders).length===28);
  check("literal_original_binders",endpoint.binders===I.parents.publicAPI.binders);
  check("literal_original_arguments",JSON.stringify(endpoint.args)===JSON.stringify(I.parents.publicAPI.args));
  check("whole_parent_first",endpoint.type.startsWith("("+I.parents.publicAPI.type+") ∧"));
  check("single_new_public_theorem",[...s.matchAll(/^theorem /gm)].length===1);
  check("public_exact_full_application",pub.includes(A.publicExample(endpoint)));
  check("public_query",pub.includes("#print axioms "+endpoint.qualified));
  check("imported_assembly",imported===A.combine([ports,I.parents.audit.body]));
  check("combined_assembly",full===A.combine([pub,ports,I.parents.audit.body]));
  const old=E.assertionBlocks(I.parents.audit.body);
  old.forEach((b,i)=>check("old_assertion_"+(i+1)+"_literal",full.includes(b)));
  const xs=E.assertionBlocks(full),qs=[...full.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  check("full_assertions_23",xs.length===23);check("full_queries_23",qs.length===23);
  let argumentCount=0;
  xs.forEach((b,i)=>{
    const assignment=R.topBoundary(b,"assign"),header=b.slice(0,assignment).trim();
    const colon=R.topBoundary(header,"colon");
    const binders=header.slice(7,colon).trim(),type=header.slice(colon+1).trim();
    const d=api.ordered_audit_contracts[i],args=A.binderArgs(binders);
    argumentCount+=args.length;
    check("audit_"+(i+1)+"_full_binders",binders===d.audit.binders&&JSON.stringify(args)===JSON.stringify(d.args));
    check("audit_"+(i+1)+"_full_type",type===d.audit.type);
    check("audit_"+(i+1)+"_full_proof",b.slice(assignment+2).trim()===d.audit.proof);
    check("audit_"+(i+1)+"_query",qs[i]===d.qualified&&qs[i]===d.query);
    const owner=d.owner.git_blob===I.files["sources/P196/Actual196TwoFourteenSuppliedFourthSixColumns.lean"].identity.git_blob?s:I.owners[d.owner.git_blob]?.body;
    check("owner_"+(i+1)+"_literal_declaration",owner?.slice(d.offset,d.offset+d.declaration.length)===d.declaration);
  });
  check("full_arguments_151",argumentCount===151);
  check("definition_body_count_15",api.ordered_audit_contracts.filter(d=>d.kind!=="theorem").length===15);
  for(const d of api.complete_source_declarations){
    check("source_API_"+d.name,s.slice(d.offset,d.offset+d.declaration.length)===d.declaration);
  }
  for(const h of inv.helper_donors){
    check("helper_"+h.name+"_donor",A.decl(I.parents.source.body,h.name)===h.exact_declaration);
    check("helper_"+h.name+"_selected",A.decl(s,h.name)===h.exact_declaration);
  }
  for(const a of inv.additions){
    check("add_"+a.path+"_exact",I.files[a.path].body===a.after&&a.before==="");
    check("inverse_"+a.path+"_identity",H.ident(a.after).git_blob===a.after_identity.git_blob);
  }
  check("inverse_parent_source",inv.unchanged_parent.full_source===I.parents.source.body);
  check("inverse_parent_audit",inv.unchanged_parent.full_audit===I.parents.audit.body);
  let edited=inv.original_unpublished_scalar_identifier_edit.before;
  for(const [before,after] of inv.original_unpublished_scalar_identifier_edit.replacements)edited=edited.replace(before,after);
  check("unpublished_identifier_forward",edited===inv.original_unpublished_scalar_identifier_edit.after);
  let reverted=edited;
  for(const [before,after] of [...inv.original_unpublished_scalar_identifier_edit.replacements].reverse())reverted=reverted.replace(after,before);
  check("unpublished_identifier_inverse",reverted===I.scalar_original);
  check("scalar_selected_literal",s.includes(edited));
  check("no_keyword_local_cases",!s.includes("have cases :"));
  check("no_fabricated_or_unsafe_proof_token",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(s));
  check("normal_options_only",JSON.stringify([...s.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]))===JSON.stringify(["autoImplicit false","Elab.async false"]));
  check("canonical_owner_qualified",s.includes("NormalizationBridge.canonical_admissible _ _ _ step4.1"));
  check("true_reflected_recurrence",s.includes("(folded_carry_transition Q J4 3 (by omega) aq.2.2.2.1).2"));
  check("true_reflected_index_normalized",s.includes("J4 - 1 - 3 = J4 - 4")&&s.includes("rw [index] at backEquation"));
  check("beta3_internal_derivation",s.includes("have betaThree : carry Q (J4 - 3) = r := by omega"));
  check("ports_only_r_bound",JSON.stringify([...s.matchAll(/ports4(?:\.\d)+/g)].map(m=>m[0]))===JSON.stringify(["ports4.2.2.1"]));
  check("actual_column_4",s.includes("actual_growing_cell J4 Q 4 aq endQ")&&s.includes("step4.2.2.1 4"));
  check("actual_column_5",s.includes("actual_growing_cell J4 Q 5 aq endQ")&&s.includes("step4.2.2.1 5"));
  check("same_shared_cell_arguments",s.includes("(carry Q 5) (carry Q (J4 - 4)) (carry Q (J4 - 5))\n    (carry Q 6) (carry Q (J4 - 6)) rBound qc4 qc5"));
  check("true_beta6_bound",s.includes("have betaSixBound : carry Q (J4 - 6) ≤ 1 := cb (J4 - 6) (by omega)"));
  check("full_parent_return",s.includes("refine ⟨previous,betaThree,betaSixBound,?_⟩"));
  check("no_later_row_map_or_new_predecessor",!s.includes("previous_columns")&&!s.includes("step5.")&&!s.includes("step6.")&&!s.includes("step7."));
  check("correct_carry_owner_in_audit",!full.includes("FoldedDecimal.carry ")&&full.includes("#print axioms DecimalDigits.carry"));
  for(const [name,b] of [["source",s],["public",pub],["ports",ports],["imported",imported],["full",full]])check(name+"_balanced_delimiters",A.balanced(b));
  return {schema:"p196-executed-source-data-checks-v1",status:rows.every(r=>r.pass)?"PASS_DATA_SOURCE_ONLY":"HAS_FAILED_CHECK",
    count:rows.length,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass),rows,
    limits:{lean_parser_runs:0,native_runs:0,provider_runs:0,host_calls:0,enumeration:0,ref_mutations:0}};
}