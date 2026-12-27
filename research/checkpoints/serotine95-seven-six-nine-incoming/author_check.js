function verifySevenSixNine(I,H,L) {
  const checks=[];
  function ck(name,value) { checks.push({name,passed:!!value}); if(!value) throw Error(name); }
  const S=I.source,A=I.audit,ds=L.declarations(S),pub=ds.filter(x=>!x.private),aud=L.auditExamples(A);
  const imports=S.split(/\r?\n/).filter(x=>x.startsWith("import ")).map(x=>x.slice(7));
  const mod="P196.Actual196NongrowthAdjacency.SevenSixNineIncomingProfile";
  const ep=mod+".actual196_seven_six_nine_incoming_profile";
  ck("input_schema",I.schema==="p196-r95-seven-six-nine-author-input-v1");
  ck("actual_source_commit",I.source_commit==="86fc0361759f535463702464d2ece7b681d7e0fd");
  ck("source_pin",H(S).git_blob==="8ddb34962f906da7110389674512164af11a528d");
  ck("audit_pin",H(A).git_blob==="035791ef92cdcbfa34030f2fd80b4d029bb66b6f");
  ck("source_bytes",H(S).bytes===10019);
  ck("audit_bytes",H(A).bytes===1318);
  ck("source_sha256",H(S).sha256==="4df8db1743e4bdce48d488b05f61ac63fd593ebfad3fd88b43cfa55e0acf0f66");
  ck("audit_sha256",H(A).sha256==="b9457eb8ae46359d0aa0eb59b5eac2f283abb8685138cf3d58c59f0a7d61e367");
  ck("imports",JSON.stringify(imports)===JSON.stringify([
    "P196.Foundations.LychrelDigitSums",
    "P196.Direct196Overflow.ZeroGapASecondActual",
    "P196.Actual196NongrowthAdjacency.SevenSixElevenAffineIncomingProfile"]));
  ck("public_count",pub.length===1);
  ck("declaration_count",ds.length===11);
  ck("endpoint",pub[0].name==="actual196_seven_six_nine_incoming_profile");
  ck("audit_count",aud.length===1);
  ck("full_raw_type_equal",pub[0].raw_type===aud[0].raw_type);
  ck("raw_type_length",pub[0].raw_type.length===829);
  ck("trimmed_type_length",pub[0].raw_type.trim().length===823);
  ck("seven_original_callers",JSON.stringify(L.explicitArguments(pub[0].raw_type))===JSON.stringify(["k","W","d","hcanon","h0","h1","h2"]));
  ck("exact_audit_application",aud[0].body.trim()==="by\n  exact "+ep+" k W d hcanon h0 h1 h2");
  ck("only_source_axiom_command",JSON.stringify([...S.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]))===JSON.stringify([ep]));
  ck("only_audit_axiom_command",JSON.stringify([...A.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]))===JSON.stringify([ep]));
  ck("autoimplicit_off",S.includes("set_option autoImplicit false"));
  ck("async_off",S.includes("set_option Elab.async false"));
  ck("no_holes_or_axioms",!(/\b(sorry|admit|native_decide|implemented_by|unsafe)\b|^\s*(axiom|opaque)\s|skipKernelTC/m.test(S+"\n"+A)));
  ck("no_by_contra",!(/\bby_contra\b/.test(S)));
  ck("donor_source_pin",H(I.generic_source).git_blob==="927aaedf22aac3bd7096c59d221ecf33b96a247b");
  const old=L.declarations(I.generic_source);
  const copied=["NgCell","ng_cell","GrowingHead","growing_head","growing_emission","high_transition","growing_head_small","ng_zero_zero","ng_zero_one_up_to_eight"];
  for(const n of copied) ck("literal_accepted_helper:"+n,ds.find(x=>x.name===n).whole===old.find(x=>x.name===n).whole);
  const donor=I.generic_acceptance.accepted.find(x=>x.module==="P196.Actual196NongrowthAdjacency.TwoElevenThirteenAffineIncomingProfile");
  ck("donor_saved_acceptance",I.generic_acceptance.checks_failed===0&&I.generic_acceptance.verified_accepted_modules.includes(donor.module));
  ck("donor_same_source",donor.source_sha256===H(I.generic_source).sha256&&donor.source_bytes===H(I.generic_source).bytes);
  ck("donor_three_pass_stages",donor.stage_receipts.length===3&&donor.stage_receipts.every(x=>x.status==="PASS"));
  ck("donor_native_identity",I.generic_acceptance.identity.head==="9295608625cc9bcc28b0ab5e97631dbebcbda549"&&I.generic_acceptance.identity.run_id===52032726183&&I.generic_acceptance.identity.job_id===160882818613&&I.generic_acceptance.identity.run_attempt===1);
  const supplier=L.declarations(I.supplier_source).find(x=>x.name==="actual196_three_thirteen_impossible"),sr=I.supplier_record;
  ck("supplier_source_pin",H(I.supplier_source).git_blob==="a89d6eef405acfa7dd6f422e324b579de84911b0");
  ck("supplier_accepted_module",sr.status==="STANDALONE_ACCEPTED_MODULE"&&sr.module==="P196.Actual196NongrowthAdjacency.SevenSixElevenAffineIncomingProfile");
  ck("supplier_same_source",sr.source_sha256===H(I.supplier_source).sha256&&sr.source_bytes===H(I.supplier_source).bytes);
  ck("supplier_three_pass",sr.stage_receipts.length===3&&sr.stage_receipts.every(x=>x.status==="PASS"));
  ck("supplier_full_two_types",sr.explicit_imported_types===2&&sr.endpoints.length===2);
  ck("supplier_obstruction_endpoint",sr.endpoints.includes(sr.module+"."+supplier.name));
  ck("supplier_eight_callers",JSON.stringify(L.explicitArguments(supplier.raw_type))===JSON.stringify(["k","W","d","hk","hcanon","hW","h0","h1"]));
  ck("supplier_only_allowed_axioms",Object.values(sr.observed_axioms).every(a=>JSON.stringify([...a].sort())===JSON.stringify(["Classical.choice","Quot.sound","propext"])));
  ck("supplier_original_object",sr.object.bytes===1467696&&sr.object.sha256==="07190bf6519402e0e6d1057db5004d21b5d84d590b205b064dae08a3b3a2fcfe");
  ck("supplier_native_head",sr.source_commit==="69d3144b6272c143248d405166be63b25fd41235");
  ck("direct_accepted_obstruction_call",pub[0].body.includes("SevenSixElevenAffineIncomingProfile.actual196_three_thirteen_impossible\n          (k-1) L r (by omega) hcanR (by omega) hn0.1 hn1.1"));
  for(const frag of ["8 ≤ W ∧ 9 ≤ k","L+1 = W ∧ 7 ≤ L","Canonical (orbit 196 (k-1)) r L","Admissible L (columnSum r L)","nextWidth (columnSum r L) L = W","nextColumns (columnSum r L) L i = columnSum d W i","carry (columnSum r L) L = 1","columnSum r L 0 = 16","columnSum r L 1 = 9","columnSum r L 2 = 9","carry (columnSum r L) 0 = 0","carry (columnSum r L) 1 = 1","carry (columnSum r L) 2 = 1","carry (columnSum r L) 3 = 1","carry (columnSum r L) (L-1) = 0","carry (columnSum r L) (L-2) = 0","carry (columnSum r L) (L-3) = 0"]) ck("public_retention:"+frag,pub[0].raw_type.includes(frag));
  const f=[],g=[];
  for(let x=0;x<=18;x++)for(let u=0;u<=1;u++)for(let v=0;v<=1;v++)for(let a=0;a<=1;a++)if(6===(x+1)%10+(16+u)%10&&u===Math.floor((x+v)/10)&&a===Math.floor((x+1)/10))f.push([x,a,u,v]);
  for(let x=0;x<=18;x++)for(let w=0;w<=1;w++)for(let a=0;a<=1;a++)if(9===(x+1)%10+9&&0===Math.floor((x+w)/10)&&a===Math.floor((x+1)/10))g.push([x,a,w]);
  ck("new_first_cell_corroboration",JSON.stringify(f)==="[[9,1,0,0]]");
  ck("new_second_cell_corroboration",JSON.stringify(g)==="[[9,1,0]]");
  ck("source_has_all_small_width_exclusions",["by_cases hfour : L = 4","by_cases hfive : L = 5","by_cases hsix : L = 6"].every(x=>S.includes(x)));
  ck("source_center_uses_admissibility",S.includes("have heven := hp.2.2.2.2 2 (by omega) (by omega)"));
  ck("current_width_clock_derived",S.includes("DecimalWidthGrowth.numeric196_width_bounds k")&&S.includes("have hk9 : 9 ≤ k := by omega"));
  ck("no_current_native_claim",I.native_acceptance===false);
  return {schema:"p196-r95-seven-six-nine-author-check-v1",status:"AUTHOR_SOURCE_PASS_NATIVE_PENDING",source_commit:I.source_commit,module:mod,endpoint:ep,source:H(S),audit:H(A),full_public_type:pub[0].raw_type,full_expanded_type:aud[0].raw_type,explicit_arguments:L.explicitArguments(pub[0].raw_type),literal_accepted_helpers:copied,new_local_equation_cases:228,checks,checks_passed:checks.length,checks_failed:0,accepted_module_rebuilds:0,accepted_module_replays:0,lean_executed:false,native_acceptance:false,independent_review:false,original196_status:"UNDECIDED"};
}
