function reviewFourEvenRepair(i,U,G,P){
 const checks=[];const check=(id,ok,detail=null)=>checks.push({id,pass:!!ok,detail});const bytes=s=>U.utf8encode(s),pin=s=>({bytes:bytes(s).length,sha256:U.sha256(bytes(s)),git_blob_sha:G(bytes(s),U)});
 const s=i.source.content,a=i.audit.content,o=i.old_source,oldD=P.declarations(o),newD=P.declarations(s),ae=P.auditExamples(a),module="P196.Actual196NongrowthAdjacency.FourElevenEvenThirdIncomingProfile",name="actual196_four_eleven_even_third_incoming_profile",endpoint=module+"."+name;
 for(const[k,c]of Object.entries({source:s,audit:a,old_source:o})){const p=pin(c);check(k+"_exact_pin",p.bytes===i.pins[k].bytes&&p.sha256===i.pins[k].sha256&&p.git_blob_sha===i.pins[k].git_blob_sha,p);}
 check("source_actual_returned_blob",i.source.sha===i.pins.source.git_blob_sha);
 check("audit_actual_returned_blob",i.audit.sha===i.pins.audit.git_blob_sha);
 check("pair_actual_metadata",i.pair.sha==="35f51dda271bb2ffc265c6923d092ae7b5137aaa"&&i.pair.tree.sha==="b974a60ae449d494e4835175d91db52344ce0ae4"&&i.pair.parents.length===1&&i.pair.parents[0].sha==="3c1aaafa4fa306a2e9e934c23a83dcfa1cfcd989");
 check("pair_exact_two_additions",i.pair_delta.changes.length===2&&i.pair_delta.changes.every(c=>!c.old&&c.current.type==="blob"));
 check("source_import_closure_unchanged",JSON.stringify(s.match(/^import .+$/gm))===JSON.stringify(o.match(/^import .+$/gm))&&s.match(/^import .+$/gm).length===1);
 check("declaration_count_and_order_unchanged",newD.length===17&&JSON.stringify(newD.map(d=>[d.name,d.private,d.kind]))===JSON.stringify(oldD.map(d=>[d.name,d.private,d.kind])));
 for(let j=0;j<oldD.length;j++){check("literal_type_"+oldD[j].name,newD[j].raw_type===oldD[j].raw_type);if(oldD[j].name!=="growing_four_even_third")check("literal_unchanged_declaration_"+oldD[j].name,newD[j].whole===oldD[j].whole);}
 const changedOld=oldD.find(d=>d.name==="growing_four_even_third"),changedNew=newD.find(d=>d.name==="growing_four_even_third");
 check("exact_single_body_replacement",o.replace(i.change.old,i.change.new)===s&&o.split(i.change.old).length===2);
 check("repair_is_private",changedNew.private&&changedOld.private);
 check("reflected_bit_cases_from_existing_bounds",changedNew.body.includes("have hvCases : v = 0 ∨ v = 1 := by omega")&&changedNew.body.includes("have htCases : t = 0 ∨ t = 1 := by omega")&&changedNew.raw_type.includes("(_hv : v ≤ 1)")&&changedNew.raw_type.includes("(_ht : t ≤ 1)"));
 check("both_cases_applied",changedNew.body.includes("rcases hvCases with rfl | rfl <;>")&&changedNew.body.includes("rcases htCases with rfl | rfl <;>"));
 check("normalization_before_omega",changedNew.body.includes("Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod] at * <;> omega"));
 check("no_new_scalar_definition",newD.length===oldD.length&&changedNew.kind==="theorem");
 check("no_unjustified_source_admissions",!/\b(sorry|admit|axiom|native_decide)\b/.test(s));
 const pub=newD.filter(d=>!d.private);check("single_public_endpoint",pub.length===1&&pub[0].name===name);
 check("audit_exact_unchanged",a===i.old_audit);
 check("full_literal_type_matches_audit",ae.length===1&&ae[0].raw_type===pub[0].raw_type);
 check("full_type_byte_lengths",bytes(pub[0].raw_type).length===2911&&bytes(pub[0].raw_type.trim()).length===2905);
 check("thirteen_callers_unchanged",JSON.stringify(P.explicitArguments(pub[0].raw_type))===JSON.stringify(["k","W","b","c","d","hk","hcanon","hW","hbb","hcb","h0","h1","h2"]));
 check("audit_standalone_context",a.startsWith("import "+module+"\n")&&a.includes("open DecimalDigits FoldedDecimal Lychrel196")&&a.includes("set_option autoImplicit false")&&a.includes("set_option Elab.async false"));
 check("same_canonical_witness_and_all_column_join",pub[0].raw_type.includes("Canonical (orbit 196 (k-1)) r L")&&pub[0].raw_type.includes("nextWidth (columnSum r L) L = W")&&pub[0].raw_type.includes("∀ i : Nat, i < W →"));
 check("original_failure_preserved",i.failure.status==="TRANSCRIPT_VALID_NO_ACCEPTED_MODULE"&&i.failure.identity.head==="a9eb44f27d221ec24c8c201b8f590f5f209f9fc2"&&i.failure.identity.run_id===52048545179&&i.failure.identity.job_id===160933830881&&i.failure.accepted_module_count===0&&i.failure.checks_failed===0);
 check("original_failure_exact_old_source",i.executed_target.source_sha256===i.pins.old_source.sha256&&i.executed_target.source_git_blob===i.pins.old_source.git_blob_sha);
 const priorPin=pin(i.prior_review_file.content);check("retained_prior_genuine_review_pin",priorPin.bytes===59558&&priorPin.git_blob_sha==="760dbe4a4080b1904edbb481da173517582edb21"&&priorPin.sha256==="3cb9a7341ad789690632e6a29f07cafd7f17f0b7384c5b7859dc0eb2c4c6ecbd");
 const failed=checks.filter(c=>!c.pass);return{schema:"p196-r95-four-even-scalar-repair-author-checks-v1",status:failed.length?"BLOCKED":"SOURCE_DELTA_STATIC_PASS_NATIVE_PENDING",checks,checks_passed:checks.length-failed.length,checks_failed:failed.length,blockers:failed,changed_declaration:"growing_four_even_third",unchanged_declarations:oldD.filter(d=>d.name!=="growing_four_even_third").map(d=>d.name),module,endpoints:[endpoint],full_type_count:1,raw_public_types:{[endpoint]:pub[0].raw_type},raw_expanded_types:{[endpoint]:ae[0].raw_type},full_public_types:{[endpoint]:pub[0].raw_type.trim()},full_expanded_types:{[endpoint]:ae[0].raw_type.trim()},argument_order:{[endpoint]:P.explicitArguments(pub[0].raw_type)},explicit_argument_counts:{[endpoint]:13},raw_type_bytes:2911,trimmed_type_bytes:2905,source:pin(s),audit:pin(a),new_scalar_diagnostic_runs:0,original_endpoint_requests:0,native_runs:0,native_acceptance:false,original196_status:"UNDECIDED"};
}
