function reviewOldestGrowth(I,H) {
  const A=I.authorInput,F=A.files,S=F.source.content,T=F.audit.content,D=I.documents;
  const checks=[],C=(name,pass)=>checks.push({name,pass:!!pass});
  const canonical=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canonical).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";
  const same=(a,b)=>canonical(a)===canonical(b);
  const pin=(text,p)=>{const h=H(text);return ["bytes","sha256","git_blob"].every(k=>h[k]===p[k]);};
  function rawType(s,name,kind="theorem") {
    const m=new RegExp("^"+kind+" "+name+"(?=\\s)","m").exec(s);
    if(!m)throw Error("Missing declaration "+name);
    const start=m.index+m[0].length,end=s.indexOf(":= by",start);
    if(end<0)throw Error("Missing proof boundary "+name);
    return s.slice(start,end);
  }
  const endpoint="actual196_sixteen_nine_small_oldest_growth_selection",module="P196.Actual196NongrowthAdjacency.SixteenNineSmallOldestGrowthSelection",full=module+"."+endpoint;
  const raw=rawType(S,endpoint),em=/^example(?=\s)/m.exec(T),expanded=T.slice(em.index+em[0].length,T.indexOf(":= by",em.index));
  const parent=rawType(F.clock_source.content,"actual196_sixteen_nine_small_clock_complete_profile");
  for(const [key,file] of Object.entries(F))C("complete_input_pin:"+key,pin(file.content,file.pin));
  for(const row of I.actualPaths){
    const file=F[row.key],actual=I.actualCommits[file.binding.commit];
    C("actual_source_path:"+row.key,actual.sha===file.binding.commit&&row.chain[0].tree===actual.tree.sha&&row.leaf.sha===file.pin.git_blob&&row.leaf.size===file.pin.bytes&&row.leaf.mode==="100644");
  }
  C("all19_actual_paths",I.actualPaths.length===19&&new Set(I.actualPaths.map(x=>x.key)).size===19&&!I.actualPaths.some(x=>x.key==="five_small_acceptance"));
  C("original_provider94_literal",F.provider_union94.content===I.provider94);
  C("current_source_origin",F.source.binding.commit==="5b8864a1fcc2dd84940aa710ceab446b19b3049a");
  C("original_audit_origin",F.audit.binding.commit==="e75e27fbadb44adb19c05d6ad33da3aaecac18fe");
  C("source_matches_root_complete_read",S===I.currentSource);
  C("audit_matches_root_complete_read",T===I.currentAudit);
  C("one_public_endpoint",same([...S.matchAll(/^theorem ([A-Za-z_0-9]+)/gm)].map(x=>x[1]),[endpoint]));
  C("six_private_declarations",[...S.matchAll(/^private theorem /gm)].length===6);
  C("one_expanded_imported_type",[...T.matchAll(/^example(?=\s)/gm)].length===1);
  C("whole_raw_source_audit_type_equal",raw===expanded);
  C("raw_type_binding",pin(raw,D.api.raw_type_pin)&&raw===D.api.raw_type&&raw===D.extension.current_raw_type);
  C("trimmed_type_binding",pin(raw.trim(),D.api.trimmed_type_pin));
  C("raw4301",H(raw).bytes===4301);
  C("parent3406",H(parent).bytes===3406);
  C("parent_full_type_binding",parent===D.extension.parent_raw_type&&pin(parent,D.extension.parent_pin));
  C("unique_added_conclusion",raw.split(D.extension.inserted_suffix).length===2);
  C("complete_type_inverse",raw.replace(D.extension.inserted_suffix,"")===parent);
  C("ten_callers",same(D.api.explicit_callers,["k","W","u","d","hcanon","hW","hu","h0","h1","h2"])&&D.api.argument_count===10);
  C("exact_audit_application",T.includes("exact "+full+" k W u d hcanon hW hu h0 h1 h2"));
  C("source_axiom_inventory",same(S.match(/^#print axioms .+$/gm),["#print axioms "+full]));
  C("audit_axiom_inventory",same(T.match(/^#print axioms .+$/gm),["#print axioms "+full]));
  C("direct_imports_exact",same(S.match(/^import .+$/gm),[
    "import P196.Foundations.LychrelDigitSums",
    "import P196.Actual196NongrowthAdjacency.SixteenNineSmallClockCompleteProfile",
    "import P196.Actual196NongrowthAdjacency.TenNineOneIncomingProfile",
    "import P196.Direct196Nongrowth.FiveSmallIncoming",
    "import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction",
    "import P196.Prefix10171.Branch1279.PhysicalTransport"]));
  C("audit_single_module_import",same(T.match(/^import .+$/gm),["import "+module]));
  C("strict_source_options",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false"));
  C("strict_audit_options",T.includes("set_option autoImplicit false")&&T.includes("set_option Elab.async false"));
  C("no_forbidden_proof_construction",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(S));
  C("no_verifier_or_linter_relaxation",!/set_option\s+(?:linter\.[^\s]+|warningAsError)\s+false/.test(S));
  const roleFiles={FiveSmall:"five_small_source",Prefix:"prefix_source",PhysicalOrbit:"physical_source",PhysicalFourth:"physical_source",TenNineOne:"ten_nine_source",Clock:"clock_source"};
  for(const ref of D.reuse.public_calls){
    const file=F[roleFiles[ref.role]],type=rawType(file.content,ref.name);
    C("exact_public_supplier:"+ref.role,type===ref.raw_type&&pin(type,ref.type_pin)&&pin(file.content,ref.source_pin));
    C("same_public_supplier_origin:"+ref.role,file.binding.commit===ref.source_binding.commit&&file.binding.path===ref.source_binding.path);
  }
  for(const [name,ref]of Object.entries(D.reuse.literal_donors)){
    C("literal_donor_current:"+name,S.includes(ref.body)&&pin(ref.body,ref.pin));
    C("literal_donor_origin:"+name,F[ref.source].content.includes(ref.body));
  }
  for(const [name,type]of Object.entries(I.foundationTypes))C("exact_foundation_interface:"+name,rawType(F.foundation_source.content,name)===type);
  const old=JSON.parse(F.old_acceptance.content);
  C("saved_accepted_report_valid",old.transcript_valid===true&&old.checks_failed===0&&old.accepted_module_count===6);
  for(const [moduleKey,fileKey]of [
    ["P196.Actual196NongrowthAdjacency.SixteenNineSmallFivePredecessorProfile","five_row_source"],
    ["P196.Actual196NongrowthAdjacency.TenNineOneIncomingProfile","ten_nine_source"]]){
    const record=old.accepted.find(x=>x.module===moduleKey);
    C("existing_native_supplier:"+fileKey,record?.status==="STANDALONE_ACCEPTED_MODULE"&&record.source_sha256===F[fileKey].pin.sha256&&record.stage_receipts.length===3&&record.stage_receipts.every(x=>x.status==="PASS"));
  }
  const small=JSON.parse(F.five_small_acceptance.content),provider=A.accepted_dependency_custody.five_small_provider;
  C("five_small_current_ordinary_blob",I.ordinaryMetadata.five_small_acceptance===F.five_small_acceptance.content);
  C("five_small_preserved_native_record",small.status==="passed"&&small.same_object_preserved===true&&small.source.sha256===F.five_small_source.pin.sha256&&same(small.object,{bytes:provider.object.bytes,sha256:provider.object.sha256})&&small.canonical_accepted_module_key===null);
  const union=JSON.parse(F.provider_union94.content),pu=union.providers.find(x=>x.module===provider.module);
  C("five_small_provider94_binding",pu.source.sha256===provider.source.sha256&&pu.object.sha256===provider.object.sha256&&pu.accepted_key===null);
  const physical=JSON.parse(A.accepted_dependency_custody.physical_summary.content).targets.find(x=>x.module==="P196.Prefix10171.Branch1279.PhysicalTransport");
  C("physical_current_ordinary_blob",I.ordinaryMetadata.physical_summary===A.accepted_dependency_custody.physical_summary.content);
  C("physical_saved_acceptance",physical.status==="PASSED"&&physical.source_sha256===F.physical_source.pin.sha256);
  const prefix=A.accepted_dependency_custody.prefix_accepted_report;
  C("prefix_inherited_accepted_report_projection",prefix.projection.status==="passed"&&prefix.projection.module_source_hash===F.prefix_source.pin.sha256&&prefix.projection.accepted_module_key==="f6bfa0ed8501ca1a0ae8cf7c14e50037993b3546423deef0e2d52b317625b0a9"&&prefix.current_full_report_read===false);
  const foundation=union.providers.find(x=>x.module==="P196.Foundations.LychrelDigitSums");
  C("foundation_existing_provider",foundation.source.sha256===F.foundation_source.pin.sha256&&foundation.accepted_key===A.accepted_dependency_custody.foundation_provider.accepted_key);
  const clock=JSON.parse(F.clock_review.content),clockEndpoint="P196.Actual196NongrowthAdjacency.SixteenNineSmallClockCompleteProfile.actual196_sixteen_nine_small_clock_complete_profile";
  C("clock_remains_native_pending",clock.status==="SOURCE_API_PASS_NATIVE_PENDING"&&clock.native_acceptance===false);
  C("clock_complete_genuine_type",clock.raw_public_types[clockEndpoint]===parent&&clock.raw_expanded_types[clockEndpoint]===parent&&clock.source.sha256===F.clock_source.pin.sha256);
  C("pending_donor_not_imported",!S.includes("import P196.Direct196Nongrowth.FiveFourTenFourthPorts")&&D.reuse.qualifications.c202_not_accepted===true);
  C("current_directed_equality_fix",F.initial_source.content.replace("  subst u\n","  rcases hu2 with rfl\n")===S&&S.includes("  intro hu2\n  rcases hu2 with rfl\n"));
  C("correction_preserves_full_type",rawType(F.initial_source.content,endpoint)===raw);
  const body=S.slice(S.indexOf(":= by",S.indexOf("theorem "+endpoint)));
  C("parent_called_once",(body.match(/SixteenNineSmallClockCompleteProfile\.actual196_sixteen_nine_small_clock_complete_profile/g)||[]).length===1);
  C("actual_ten_nine_called_once",(body.match(/TenNineOneIncomingProfile\.actual196_ten_nine_one_incoming_profile/g)||[]).length===1);
  for(const [clock,row,width]of [["k-1","r","W"],["k-2","s","W"],["k-3","t","W"],["k-4","v","W"],["k-5","z","(W-1)"],["k-6","a","L"]])C("retained_actual_row:"+row,raw.includes("Canonical (orbit 196 ("+clock+")) "+row+" "+width));
  C("same_sixth_clock",body.includes("have hclock : (k-5)-1 = k-6")&&body.includes("simpa only [hclock] using hcanA0"));
  C("new_clause_guard_only",D.extension.inserted_suffix.includes("(u = 2 → 11 ≤ k ∧ 8 ≤ W ∧ 3 ≤ columnSum z (W-1) 3"));
  C("sixth_growth_width_and_complete_map",D.extension.inserted_suffix.includes("carry (columnSum a L) L = 1")&&D.extension.inserted_suffix.includes("nextWidth (columnSum a L) L = W-1 ∧ L+1 = W-1")&&D.extension.inserted_suffix.includes("(∀ i : Nat, i < W-1 →"));
  C("sixth_prefix_and_both_carry_sides",D.extension.inserted_suffix.includes("= [9,9,11]")&&D.extension.inserted_suffix.includes("= [0,0,0,1]")&&D.extension.inserted_suffix.includes("= [1,1,1,b]"));
  C("width_six_boundary_retained",D.extension.inserted_suffix.includes("(L = 6 → b = 1)")&&body.includes("hmapA,b,hb,hprefixA,hlowA,hhighA,hcorner"));
  C("retained_lower_uses_same_maps",body.includes("(hmapV 3 (by omega)) (hmapZ 3 (by omega))")&&body.includes("hhighT.2.2.2 hlowV.2.2.2 hhighV.2.2.2"));
  C("private_actual_cap_keeps_clock_and_width",S.includes("(hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)")&&S.includes("(k W : Nat) (d : Nat → Nat) (hk : 3 ≤ k)"));
  C("private_actual_cap_excludes_specific_prefix",S.includes("DecimalPrefixObstruction.numeric_after_two_no_prefix\n        196 k")&&S.includes("False.elim (forbidden ⟨by omega,q0,q1,q2⟩)"));
  C("private_actual_cap_uses_growth_physics",S.includes("P196.Prefix10171.Branch1279Transport.physical_fourth_growth\n        q (columnSum d W) L W hs ha hg"));
  C("nongrowth_contradiction_uses_same_sixth",body.includes("(k-6) L a (by omega) hcanA")&&body.includes("have hjoined := hmapA 3 (by omega)")&&body.includes("have hlow4 : carry (columnSum a L) 4 = 1"));
  C("new_clock_bound_uses_sixth_row",body.includes("canonical_clock_width_upper (k-6) L a hcanA"));
  C("source_not_selected",D.api.selected_for_native===false&&A.candidate.selected_for_native===false);
  C("source_not_native_accepted",D.api.native_acceptance===false&&A.boundary.native_acceptance!==true);
  C("reported_author143_separate",I.authorChecks.checks_passed===143&&I.authorChecks.checks_failed===0);
  C("actual_author_final",I.authorFinal.sha==="54daf4541561ab3dff15f3b9a731de207f9d120f"&&I.authorFinal.parents.length===1&&I.authorFinal.parents[0].sha==="8075c8a563bd852e8b5d408184a5592e2f4231d9");
  C("author_receipt_current_pins",same(I.authorReceipt.source_pin,F.source.pin)&&same(I.authorReceipt.audit_pin,F.audit.pin)&&I.authorReceipt.full_endpoints===1&&I.authorReceipt.explicit_arguments===10);
  return {schema:"p196-root95-oldest-growth-source-review-checks-v1",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,native_execution:false,source_or_audit_changes:0};
}
