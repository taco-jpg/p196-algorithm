function validate1112(input,H) {
  const checks=[];const check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const p=input.author_files,s=p["RootEightPhaseTenTwelveOneElevenTwelveExclusion.lean"],manifest=JSON.parse(p["manifest.json"]);
  for(const row of manifest.files){check("file_sha:"+row.path,H.sha256(p[row.path])===row.sha256);check("file_bytes:"+row.path,H.utf8(p[row.path]).length===row.bytes);}
  check("manifest_exact_inventory",Object.keys(p).length===manifest.files.length+1);
  check("source_pin",H.sha256(s)===input.expected.source);check("source_size",H.utf8(s).length===5932);
  const info=H.inspectLeanSource(s);check("two_exact_imports",JSON.stringify(info.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseSevenNextFronts","P196.UniformCapLeftTailDynamics.RootEightPhaseSevenElevenNextLower"]));
  check("three_full_headers",Object.keys(info.declarations).length===3);check("two_public_audits",info.audits.length===2);
  for(const row of JSON.parse(p["all_headers.json"])){const found=Object.values(info.declarations).find(x=>x.header.startsWith((row.private?"private theorem ":"theorem ")+row.name+"\n"));check("header:"+row.name,!!found&&found.header+" by"===row.text);}
  check("no_admitted_proof",!/\b(sorry|admit|unsafe)\b/.test(s));check("no_new_axiom",!/(^|\n)\s*axiom\s/.test(s));
  check("accounting_namespace",s.includes("open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge"));
  check("bounded_three_head_cases",s.includes("have hcases : f=7 ∨ f=8 ∨ f=9 := by omega"));
  check("actual_F_reverse_quotient",s.includes("let c := exitCarry J.reverse 0")&&s.includes("have hFr' : (f+c)/10=0"));
  check("actual_E_reverse_quotient",s.includes("let k := exitCarry K.reverse 0")&&s.includes("have hEr : exitCarry (e::K).reverse 0=(e+k)/10"));
  check("full_aligned_terminal8",s.includes("hEfull : E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8]"));
  check("full_phase8_terminal16",s.includes("hfull : phase8Residual E 0 5=D++[16]"));
  check("F_nil_retained",s.includes("| nil => exact hFne rfl"));check("D_nil_retained",s.includes("| nil => exact hDne rfl"));
  check("same64_constructor_fields",input.constructor_binding.equal&&input.constructor_binding.provider.length===64);
  check("single_full_B12_supplier",(s.match(/:=\n    returning_phase10_twelve_one_phase7_four_fronts/g)||[]).length===1);
  check("actual_middle_branch_reverse_projection",s.includes("· exact hh.2.2.2.2.1"));
  check("other_branch_tail_head_transport",s.includes("(h9word.symm.trans hh.2.2.1)")&&s.includes("have hb3 : b=3")&&s.includes("have hp15 : p=15"));
  check("same_F_row7",s.includes("have hrow7' : Q 7=8::11::12::F"));
  check("early_lower_argument_order",s.includes("Q h 8 (by decide) (by decide) F hFne hrow7'"));
  check("early_lower_same_bound",s.includes("have hlower : 7≤F.headD 0 := by omega"));
  check("complete_raw_call",s.includes("F E D hF hFne hlower hE hDne hFr0 hDr0 hEfull1 hfull5"));
  const lower=p["dependencies/RootEightPhaseSevenElevenNextLower.lean"],lr=JSON.parse(input.lower_review);
  check("lower_source_pin",H.sha256(lower)===input.expected.lower);check("lower_review_pin",H.sha256(input.lower_review)===input.expected.lowerReview);
  check("lower_review_candidate",lr.candidate.source_sha256===input.expected.lower&&lr.status==="PASS_STATIC_SOURCE_MATHEMATICS_AND_API");
  check("lower_header_d8",lower.includes("(d : Nat) (hd : 1≤d) (hd8 : d≤8)")&&lower.includes("d≤F.headD 0+1"));
  check("adopted_edges_review_exact",H.sha256(p["adopted_reviews/edges_cap_review.json"])===input.expected.edgesReview);
  const edges=p["dependencies/RootEightPhaseSevenTwelveOneEdges.lean"];
  check("phase8_complete_definition",edges.includes("List.zipWith (·+·) (digits E k++[8+exitCarry E k])\n    ((x+exitCarry E.reverse 0)%10::(digits E.reverse 0).reverse)"));
  const core=JSON.parse(input.core_text);check("actual501_core_pin",H.sha256(input.core_text)===input.expected.core);check("actual501_count",core.pairs.length===501);
  for(const row of JSON.parse(p["accepted_support.json"])){const found=core.pairs.find(x=>x.module===row.module);check("accepted_tuple:"+row.module,!!found&&found.source_sha256===row.source_sha256&&found.object_sha256===row.object_sha256&&JSON.stringify(found.imports)===JSON.stringify(row.imports));}
  const n=core.pairs.find(x=>x.module==="P196.N152CarrySeparation.NeutralRunInverse");check("neutral_source_pin",n&&H.sha256(input.neutral_source)===n.source_sha256);
  check("aligned_cons_exact_API",input.neutral_source.includes("theorem aligned_cons (a : Nat) (A : List Nat) (l h : Nat) :\n    aligned (a::A) l h = ((a+l)%10 + (a+exitCarry A.reverse h)%10) ::\n      aligned A ((a+l)/10) h"));
  const inverse=p["dependencies/RootEightPhaseNineTwoCellSource.lean"];
  check("actual_s17_reverse_zero_branch",inverse.includes("(r=3 ∧ s=17 ∧ L=11::8::D ∧\n    exitCarry D 0=1 ∧ exitCarry D.reverse 1=0"));
  const hist=JSON.parse(p["history/specification_failure.json"]);check("wrong_s18_history_explicit",hist.status==="FAILED_UNEXECUTED_DRAFTS_NOT_PROOFS"&&hist.affected_published_claims.length===0&&hist.execution.compiler_calls===0);
  check("new_candidate_not_accepted",!core.pairs.some(x=>x.module.endsWith(".RootEightPhaseTenTwelveOneElevenTwelveExclusion")));
  check("pending_nextfronts_not_silently_accepted",!core.pairs.some(x=>x.module.endsWith(".RootEightPhaseSevenNextFronts")));
  return {schema:"p196-eleven-twelve-exclusion-cap-metadata-checks/v1",engine:"V8 text/hash/interface metadata only",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),source_execution:false};
}
