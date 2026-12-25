// Independent source/data checks only; no Lean, filesystem, network, object, or arithmetic search.
function validateN5(packet, binding, actual, H) {
  const checks=[];
  const check=(name,pass)=>{checks.push({name,pass:Boolean(pass)});if(!pass)throw new Error(name);};
  check("twenty-seven-files",Object.keys(packet).length===27 && binding.files.length===27 && actual.length===27);
  for(const row of binding.files){
    const s=packet[row.path],a=actual.find(x=>x.path===row.path);
    check("content:"+row.path,typeof s==="string"&&H.sha256(s)===row.sha256&&H.utf8(s).length===row.utf8_bytes);
    check("actual-tree:"+row.path,a&&a.git_blob_sha===row.git_blob_sha&&a.utf8_bytes===row.utf8_bytes&&a.mode==="100644");
  }
  check("exact-total-bytes",Object.values(packet).reduce((n,s)=>n+H.utf8(s).length,0)===538301);
  const source=packet["RootEightOpeningSixteenFiveExclusion.lean"];
  const own=H.inspectLeanSource(source),parentSource=packet["support/RootEightOpeningSixteenHighPhaseFourRows.lean"],parent=H.inspectLeanSource(parentSource);
  check("exact-current-source",H.sha256(source)==="d4fb8f6fb5cbc4bbc319aa27b1fe48dde78a4bf45721c47622f809d972bbf0fd"&&H.utf8(source).length===31549);
  check("exact-two-imports",JSON.stringify(own.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightOpeningSixteenHighPhaseFourRows","P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenNineExclusion"]));
  check("two-audited-endpoints",JSON.stringify(own.audits)===JSON.stringify(["UniformCapLeftTailDynamics.OpeningSixteenFiveExclusion.five_opening_phase6_next_carry_zero","UniformCapLeftTailDynamics.returning_phase10_twelve_one_sixteen_high_without_five"]));
  check("twelve-declarations",Object.keys(own.declarations).length===12);
  const oldName="returning_phase10_twelve_one_sixteen_high_phase4_rows",newName="returning_phase10_twelve_one_sixteen_high_without_five";
  const oh=parent.declarations["UniformCapLeftTailDynamics."+oldName].header, nh=own.declarations["UniformCapLeftTailDynamics."+newName].header;
  const prefix=oh.replace(oldName,newName).slice(0,-2).trimEnd();
  check("literal-old-public-result",nh.startsWith(prefix+" ∧"));
  const main=own.declarations["UniformCapLeftTailDynamics."+newName],body=source.slice(main.start+main.header.length);
  const obtains=[...body.matchAll(/obtain\s+⟨([\s\S]*?)⟩\s*:=/g)],returns=[...body.matchAll(/exact\s+⟨([\s\S]*?)⟩/g)];
  const on=obtains[0][1].split(",").map(x=>x.trim()),rn=returns.at(-1)[1].split(",").map(x=>x.trim());
  check("exact-160-to-161",on.length===160&&rn.length===161);
  check("exact-ordered-constructor-prefix",JSON.stringify(rn.slice(0,160))===JSON.stringify(on)&&rn[160]==="hhigh_refined");
  const parBody=parentSource.slice(parent.declarations["UniformCapLeftTailDynamics."+oldName].start+oh.length);
  const parReturns=[...parBody.matchAll(/exact\s+⟨([\s\S]*?)⟩/g)],pr=parReturns.at(-1)[1].split(",").map(x=>x.trim());
  check("obtained-parent-order",JSON.stringify(pr)===JSON.stringify(on));
  const deps=JSON.parse(packet["dependency_bindings.json"]);
  check("two-direct-api-bindings",deps.direct_imports.length===2);
  for(const d of deps.exact_api_snapshots){
    check("api-pin:"+d.module,H.sha256(packet[d.path])===d.source_sha256&&H.utf8(packet[d.path]).length===d.utf8_bytes);
  }
  const coreText=packet["evidence/accepted509_core.json"],core=JSON.parse(coreText),pairs=JSON.parse(packet["accepted_api_pairs.json"]);
  check("exact509-core",H.sha256(coreText)==="dc2715645720d2d9190ddb522d495cc0bafba41105d46e501aa3efd40f5a7730"&&core.pairs.length===509);
  check("six-accepted-api-pairs",pairs.pairs.length===6);
  for(const p of pairs.pairs){const f=core.pairs.find(x=>x.module===p.module);check("accepted-api:"+p.module,f&&f.source_sha256===p.source_sha256&&f.object_sha256===p.object_sha256&&JSON.stringify(f.imports)===JSON.stringify(p.imports));}
  const r0=JSON.parse(packet["adopted_reviews/high_seven_rows_root_review.json"]),r1=JSON.parse(packet["adopted_reviews/late_nine_exclusion_tail_review.json"]);
  check("exact-root-parent-review",H.sha256(packet["adopted_reviews/high_seven_rows_root_review.json"])==="4bbd591539de1a149d479d11721a6412393d16b51deebf528fb0ea0c44454df5"&&r0.source.sha256===H.sha256(parentSource)&&r0.status==="PASS_STATIC_MATHEMATICS_API_AND_WITNESS_PRESERVATION");
  check("exact-tail-late-review",H.sha256(packet["adopted_reviews/late_nine_exclusion_tail_review.json"])==="b2591cb30a10eb76fed3a76cac04759a63150b83714708d497b10bc1ab03ca82"&&r1.source_sha256===H.sha256(packet["support/RootEightThirteenTwelveSixteenNineExclusion.lean"])&&r1.status==="PASS_STATIC_SOURCE_MATHEMATICS_AND_API");
  const peel=H.inspectLeanSource(packet["support/RootEightOpeningThirteenTwelvePhaseFourPeel.lean"]);
  check("stable-phase2-private-header",peel.declarations["UniformCapLeftTailDynamics.OpeningThirteenTwelvePhaseFourPeel.phase2_cons_stable"].header.includes("(hlow : (k+s/10)/10=k/10)"));
  check("stable-phase4-private-header",peel.declarations["UniformCapLeftTailDynamics.OpeningThirteenTwelvePhaseFourPeel.phase4_cons_stable"].header.includes("(hlow : (k+v/10)/10=k/10)"));
  const high=packet["support/RootEightOpeningSixteenHighPhaseFour.lean"],early=packet["support/RootEightOpeningThirteenTwelvePhaseFour.lean"];
  check("exact-phase2-alias",high.includes('macro "ffba_sixteen_high_phase2_cons" : term =>')&&high.includes("OpeningThirteenTwelvePhaseFourPeel.phase2_cons_stable))"));
  check("exact-phase4-alias",high.includes('macro "ffba_sixteen_high_phase4_cons" : term =>')&&high.includes("OpeningThirteenTwelvePhaseFourPeel.phase4_cons_stable))"));
  check("exact-preimage-alias",early.includes('macro "ffba_opening_phase4_preimage" : term =>')&&early.includes("RootEightBackwardArithmetic.digit_preimage_pair))"));
  const back=H.inspectLeanSource(packet["support/RootEightBackwardArithmetic.lean"]);
  check("accepted-inverse-complete-header",back.declarations["UniformCapLeftTailDynamics.RootEightBackwardArithmetic.digit_preimage_pair"].header.includes("(h : (x+k)/10+x%10=d ∨ (x+k)/10+(x+1)%10=d+1)"));
  const fragments={
    "phase2-full-terminal16":"(htwo : phase2Residual E e=D++[16])",
    "phase4-full-terminal10":"(hfour : phase4Residual C 10=N++[10])",
    "phase6-full-terminal4":"(hsix : phase6Residual L 9=H++[4])",
    "phase2-stable-true-low":"have hstable : (a+e/10)/10=a/10",
    "phase2-private-call-arguments":"ffba_sixteen_high_phase2_cons T a e hstable",
    "phase4-private-call-arguments":"ffba_sixteen_high_phase4_cons W 13 10 (by decide)",
    "phase4-empty-D-actual-forward":"| nil => simp [exitCarry] at hDf",
    "phase4-empty-M-full-length":"have hh' : W.length+1+1=1",
    "phase4-neutral-nine-actual-carry":"have hrone : r=1 := by omega",
    "phase4-target-true-reverse":"have hmr : (m+exitCarry P.reverse 1)/10=1",
    "phase4-target-head-set":"M≠[] ∧ (M.headD 0=9 ∨ M.headD 0=10 ∨ M.headD 0=11)",
    "next-aligned-genuine-low-zero":"aligned M 0 1",
    "next-aligned-neutral-nine":"have hr1 : r=1 := by omega",
    "phase6-output-head-seven":"have ho : o≤7 := by",
    "phase6-true-next-outlet-zero":"exitCarry O.reverse 0=0",
    "phase6-complete-peel":"phase6Residual (12::V) 9=2::phase6Residual V 12",
    "phase6-empty-H-terminal":"have hfull : 2::phase6Residual V 12=H++[4]",
    "actual-N-tail-reverse-one":"(hNr : exitCarry N.tail.reverse 1=1)",
    "same-early-L-image":"L=N152CarrySeparation.NeutralRunInverse.aligned N 1 1",
    "same-late-F-equality":"have hid : F=F7 := by",
    "same-late-F-physical-transport":"(h7word.symm.trans hrow7)",
    "same-late-F-double-tail":"exitCarry F7.tail.tail.reverse 0=1",
    "same-late-F-no-nine":"have hdnot : D.tail.headD 0≠9 := hnot hf16",
    "same-B12-parent-call":"Q h R z hz hrow10 V B12 htrace F7 hrow7 h16 hf2",
    "no-d55-new-dependency":"returning_phase10_twelve_one_sixteen_second_ne_nine",
    "refinement-nonfive":"N.headD 0≠5 ∧ (N.headD 0=6 ∨ N.headD 0=7 ∨ N.headD 0=8)",
    "retained-F-six-possibility":"F7.tail.headD 0=3 ∨ F7.tail.headD 0=6 ∨",
    "fixed-heartbeats":"set_option maxHeartbeats 4000000",
    "fixed-depth":"set_option maxRecDepth 10000",
    "accounting-namespace":"open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge",
    "opening-sources-namespace":"open PhaseSixThirteenTwelveSixteenSources"
  };
  for(const[n,s]of Object.entries(fragments))check(n,source.includes(s));
  check("no-placeholder-or-native-search",!/\b(?:sorry|admit|native_decide|run_tac|evalTactic|by_contra)\b/.test(source));
  check("no-simplifier-procedure-rewrite",!/(?:rw|rewrite)\s*\[[^\]]*Nat\.reduce/.test(source));
  check("no-Nat-reduceEq",!source.includes("Nat.reduceEq"));
  check("no-frozen38-edit",deps.frozen_completion38_changed===false);
  return{schema:"p196-independent-source-data-validation/v1",status:"PASS",check_count:checks.length,checks,source_sha256:H.sha256(source),source_utf8_bytes:H.utf8(source).length,old_fields:160,new_fields:161,independent_review_requires_mathematical_reading:true};
}
