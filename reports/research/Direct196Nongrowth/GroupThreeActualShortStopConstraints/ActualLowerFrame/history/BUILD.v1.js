return function buildActualLowerFrame(I) {
  const {H,U}=new Function(I.utils+"return {H,U};")();
  const checks=[];
  const ck=(name,passed,evidence=null)=>{
    checks.push({name,passed:!!passed,evidence});
    if(!passed)throw Error(name);
  };
  for(const [key,v] of Object.entries(I.dependencies)){
    const p=H.textPin(v.raw);
    ck("Whole immutable input "+key,
      p.bytes===v.pin.bytes&&p.sha256===v.pin.sha256&&p.git_blob===v.pin.git_blob,p);
  }
  const D=I.dependencies;
  const mod="P196.Direct196Nongrowth.GroupThreeCutEightActualLowerFrame";
  const name="actual_lower_eighth_correlated_guards";
  const fq=mod+"."+name;
  const actualize=raw=>raw.replace(/\bf\b/g,"__SAME_F_COLUMN_SUM__")
    .replace(/\bL\b/g,"W").replace(/__SAME_F_COLUMN_SUM__/g,"(columnSum f W)");
  const undo=raw=>raw.replace(/\(columnSum f W\)/g,"f").replace(/\bW\b/g,"L");
  const lower=U.signature(D.lower.raw,"lower_eighth_exit_correlated_frame");
  const guard=U.signature(D.lower_guard.raw,"lower_eighth_guard_restrictions");
  const oldType=actualize(lower.returnType.trim());
  ck("Entire lower-frame result has exact inverse",undo(oldType)===lower.returnType.trim());
  ck("Literal lower result remains in guard supplier",
    guard.returnType.includes(lower.returnType.trim()));
  const mark="    carry s 8=1 ∧ 5≤s 8 ∧ s 8≤16 ∧";
  const at=I.proofs.generic_extra_return.indexOf(mark);
  ck("Unique restriction body anchor",at>=0&&I.proofs.generic_extra_return.lastIndexOf(mark)===at);
  const genericRestriction=I.proofs.generic_extra_return.slice(at).trim();
  const restriction=actualize(genericRestriction);
  ck("All lower-guard restrictions have exact inverse",undo(restriction)===genericRestriction);
  ck("Restriction source is retained verbatim",
    guard.returnType.includes(genericRestriction));
  const returnType="10≤columnSum f W 8 ∧ columnSum f W 8≤12 ∧\n    ("+
    oldType+") ∧\n    ("+I.proofs.actual_scope.trim()+"\n    "+restriction+")";
  const publicRaw=I.proofs.public_header+"    "+returnType+" := by\n"+I.proofs.public_proof;
  const congruence=U.decl(D.high_actual.raw,"nongrowing_columns_congr");
  const imports=[
    "P196.Foundations.LychrelDigitSums",
    "P196.Direct196Nongrowth.Actual",
    "P196.Direct196Nongrowth.GroupThreeCutEightExactBounds",
    "P196.Direct196Nongrowth.GroupThreeCutEightLowerGuard"
  ];
  const source=imports.map(x=>"import "+x).join("\n")+
    "\n\n/-! SOURCE_ONLY_UNCOMPILED. The same canonical F and future palindrome supply the exact eighth-column interval. The entire correlated lower frame is retained. All three later nongrowth clocks transport the ordinary palindrome guard to every column of the same S; no tail or extra caller premise is supplied. -/\n"+
    "set_option autoImplicit false\nset_option Elab.async false\n"+
    "set_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n"+
    "open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n"+
    "open Direct196Nongrowth\nnamespace "+mod+"\n\n"+
    congruence+"\n"+I.proofs.guard_bridge+"\n"+I.proofs.bad_guard+"\n"+
    publicRaw+"\nend "+mod+"\n";
  const sig=U.signature(source,name);
  const sourceType=sig.binderText+" :\n    "+sig.returnType.trim();
  const namedGuard="_root_.Direct196Nongrowth.DoubleLowGuard (s i)\n"+
    "        (carry s i+carry s (N+1-1-i))\n"+
    "        (carry (nextColumns s (N+1)) i+\n"+
    "          carry (nextColumns s (N+1)) (N+1-1-i))";
  const a="(s i)",b="(carry s i+carry s (N+1-1-i))";
  const c="(carry (nextColumns s (N+1)) i+carry (nextColumns s (N+1)) (N+1-1-i))";
  const expandedGuard="("+a+"%5=0 ∨ ("+a+"%5=1 ∧ 2*"+b+"+"+c+"≤5) ∨\n"+
    "      ("+a+"%5=2 ∧ "+b+"=0 ∧ "+c+"≤1) ∨\n"+
    "      ("+a+"%5=4 ∧ ("+b+"=2 ∨ ("+b+"=1 ∧ 1≤"+c+"))))";
  const expandedType=U.one(sourceType,namedGuard,expandedGuard,"literal actual guard expansion");
  const app="@"+fq+" "+sig.names.join(" ");
  const audit="import "+mod+"\n\n"+
    "open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n"+
    "open Direct196Nongrowth\n\n"+
    "example "+expandedType+" :=\n  "+app+"\n\n"+
    "#check @"+fq+"\n#print axioms "+fq+"\n";
  ck("Seven original actual callers",U.json(sig.names)===U.json(["t","W","f","ht","hf","hRoom","hPrefix"]),sig.names);
  ck("Only conclusion-side palindrome guard",
    sig.returnType.startsWith("Palindrome (orbit 196 (t+7)) →\n")&&
    !sig.binderText.includes("hPal")&&!sig.binderText.includes("hF8"));
  ck("No additional lower-bound implication",!sig.returnType.includes("10≤columnSum f W 8 →"));
  ck("Canonical row is the exact original time",
    sig.binderText.includes("Canonical (orbit 196 (t-3)) f W"));
  ck("All eight original prefix coefficients retained",
    sig.binderText.includes("[18,16,13,5,17,6,9,9]"));
  ck("Exact interval is a proved conclusion",returnType.startsWith("10≤columnSum f W 8 ∧ columnSum f W 8≤12 ∧"));
  ck("Frozen lower frame is literal after actual substitution",source.includes("("+oldType+") ∧"));
  ck("Frozen guard restrictions are literal after actual substitution",source.includes(restriction+") := by"));
  ck("Actual audit applies all seven arguments",audit.includes(app+"\n"));
  ck("Expanded audit inverse exact",
    U.one(expandedType,expandedGuard,namedGuard,"audit inverse")===sourceType);
  ck("No unexpanded guard in literal audit",!expandedType.includes("DoubleLowGuard"));
  ck("Actual reflected index retained",expandedType.includes("N+1-1-i")&&!expandedType.includes("N+1-i"));
  ck("Exactly one public theorem",source.split("\n").filter(x=>x.startsWith("theorem ")).length===1);
  ck("No unresolved proof placeholders",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(source));
  ck("Exact accepted Foundation import",
    imports[0]==="P196.Foundations.LychrelDigitSums"&&!source.includes("import P196.Direct196Nongrowth.Foundation"));

  ck("Literal finite congruence helper copied from reviewed actual bound",
    U.decl(source,"nongrowing_columns_congr")===congruence,H.textPin(congruence));
  for(const [label,raw] of Object.entries(I.proofs.literal_blocks)){
    ck("Reviewed actual transport block "+label,
      D.high_actual.raw.includes(raw)&&I.proofs.guard_bridge.includes(raw),H.textPin(raw));
  }
  const requiredBridge=[
    "iterPairs_representation",
    "congrArg (fun st : Nat × (Nat → Nat) => st.1) hSame",
    "rw [hWidth] at hs hRep",
    "have hTime : t-3+7=t+4 := by omega",
    "LychrelCertificates.orbit_add",
    "simpa only [hSame] using he",
    "have hFiniteOne := nongrowing_columns_congr",
    "have hFiniteTwo := nongrowing_columns_congr",
    "three_nongrowth_palindrome_iff",
    "(t+4) (W+4) s hsAt hsZero hsOneZero hsTwoZero",
    "have hm : W+4-1-i<W+4 := by omega",
    "rw [hFinite i hi,hl,hb,hnl,hnb] at hg"
  ];
  for(const t of requiredBridge)ck("Actual-row bridge uses "+t,I.proofs.guard_bridge.includes(t));
  ck("Three source nongrowth clocks remain explicit",
    ["hvZero","hvOneZero","hvTwoZero"].every(n=>I.proofs.guard_bridge.includes(n)));
  ck("Coefficient and all four incoming carries transported",
    ["have hl :=","have hb :=","have hnl :=","have hnb :="].every(t=>I.proofs.guard_bridge.includes(t)));
  ck("No extensional equality outside known width",
    !/\b(funext|Classical\.choose)\b/.test(I.proofs.guard_bridge));
  ck("The twelve-valued bad branch retains its actual low carry",
    I.proofs.bad_guard.includes("(s 6=12 ∧ carry s 6=1)")&&
    I.proofs.bad_guard.includes("⟨hS12,hLow⟩"));
  ck("Both residue-three bad coefficients use existing guard API",
    U.count(I.proofs.bad_guard,"double_guard_excludes_three")===2);
  ck("Bad-branch endpoints are within the same S width",
    I.proofs.bad_guard.includes("(hRoom : 8≤N)")&&
    I.proofs.bad_guard.includes("hGuards 6 (by omega)")&&
    I.proofs.bad_guard.includes("hGuards 7 (by omega)"));
  const expectedInterval=U.signature(D.interval.raw,"actual_eighth_exit_between_ten_and_twelve");
  ck("Exact interval supplier has unchanged eight callers",
    U.json(expectedInterval.names)===U.json(["t","W","f","ht","hf","hRoom","hPrefix","hPal"]));
  ck("Exact interval supplier supplies both actual bounds",
    expectedInterval.returnType.includes("10≤columnSum f W 8")&&
    expectedInterval.returnType.includes("columnSum f W 8≤12"));
  const requiredPublic=[
    "GroupThreeCutEightExactBounds.actual_eighth_exit_between_ten_and_twelve",
    "t W f ht hf hRoom hPrefix hPal",
    "NormalizationBridge.canonical_admissible",
    "GroupThreeCutEightLowerGuard.lower_eighth_guard_restrictions",
    "(columnSum f W) W hAdm hRoom hPrefix hF8lo hF8hi",
    "refine ⟨hF8lo,hF8hi,hOld,?_⟩",
    "actual_seven_step_guards t W f s ht hf hSameS hSNG hTNG hWNG hPal",
    "have hBad := hUpper.2.2.2.2",
    "have hGuard8 := hGuards 8 (by dsimp only [N]; omega)",
    "have hRestricted := hGen.2 hD0 hGuard8",
    "exact ⟨hD0,hGuards,hRestricted⟩"
  ];
  for(const t of requiredPublic)ck("Exact public composition "+t,I.proofs.public_proof.includes(t));
  const aliases=[
    "let N := W+3","let a := nextColumns (columnSum f W) W",
    "let e := nextColumns a (W+1)","let d := nextColumns e (W+2)",
    "let u := nextColumns d N","let r := nextColumns u N",
    "let q := nextColumns r N","let s := nextColumns q N"
  ];
  for(const t of aliases)ck("Same row alias "+t,
    I.proofs.actual_scope.includes(t)&&I.proofs.public_proof.includes(t));
  ck("Entire upper bad alternative is excluded internally",
    I.proofs.public_proof.includes("rcases hCases with hUpper | hLower")&&
    I.proofs.public_proof.includes("actual_guard_bad_values s (N+1)")&&
    I.proofs.public_proof.includes("· exact hLower.1"));
  const retained=[
    "carry s 8=1","5≤s 8","s 8≤16",
    "r 8≠12","r 8=9 →","r 8=10 →","r 8=14 →","r 8=16 →","r 8=17 →",
    "backCarry d N 9=0","backCarry u N 9=0","backCarry r N 9=0",
    "backCarry q N 9=0"
  ];
  for(const t of retained)ck("Retained lower correlated restriction "+t,restriction.includes(t));
  const lowerReview=JSON.parse(D.lower_review.raw);
  ck("Independent lower581 reproduction binds exact lower source",
    lowerReview.checks===581&&lowerReview.findings===18&&
    lowerReview.source.git_blob===D.lower.pin.git_blob&&
    lowerReview.status==="PASS_SOURCE_ONLY_UNCOMPILED");
  const highReview=JSON.parse(D.high_review.raw);
  ck("Independent high132 review binds exact copied transport source",
    highReview.checks_passed===132&&highReview.findings_count===14&&
    highReview.candidate.source.git_blob===D.high_actual.pin.git_blob&&
    highReview.status==="PASS_SOURCE_ONLY_UNCOMPILED");
  ck("Canonical guard theorem is an existing exact dependency",
    D.actual.raw.includes("theorem three_nongrowth_palindrome_iff"));
  ck("Exact ordinary guard definition remains input",
    D.double.raw.includes("def DoubleLowGuard")&&D.double.raw.includes("a % 5 = 2 ∧ s = 0"));
  const sourcePin=H.textPin(source),auditPin=H.textPin(audit);
  const metadata={
    schema:"p196-cut-eight-actual-lower-endpoints-v1",
    status:"SOURCE_ONLY_UNCOMPILED",
    module:mod,source_path:"GroupThreeCutEightActualLowerFrame.lean.txt",
    audit_path:"ImportedAudit.lean.txt",imports,source:sourcePin,audit:auditPin,
    endpoints:[{name,fully_qualified_name:fq,argument_count:sig.names.length,
      arguments:sig.names,complete_type:sourceType,expanded_audit_type:expandedType}],
    dependency_status:I.dependency_status
  };
  const provenance={
    schema:"p196-cut-eight-actual-lower-provenance-v1",
    current:{source:sourcePin,audit:auditPin},
    immutable_inputs:Object.fromEntries(Object.entries(D).map(([k,v])=>[k,v.pin])),
    literal_helper:{name:"nongrowing_columns_congr",source:D.high_actual.pin,fragment:H.textPin(congruence)},
    retained_lower_result:{source:D.lower.pin,original_type:H.textPin(lower.returnType.trim()),
      actual_type:H.textPin(oldType),inverse:"Replace exact (columnSum f W) with f, then word W with L."},
    retained_guard_restrictions:{source:D.lower_guard.pin,original:H.textPin(genericRestriction),
      actual:H.textPin(restriction),inverse:"Same capture-free actual-row substitution."},
    public_guards:{caller_count:7,conclusion_side:["Palindrome (orbit 196 (t+7))"],
      bounds_derived_from:D.interval.pin},
    history:I.history,dependency_status:I.dependency_status,
    actions:{native:false,host:false,provider_original:false,ref:false,old_census:false,
      old_certificate_replay:false,old_source_mutation:false}
  };
  const findings=[
    "The seven callers are the original time, width, canonical digits, time bound, canonicality, width bound and eight fixed folded coefficients.",
    "Only the future palindrome is a conclusion-side implication; both F8 bounds are obtained from the exact same canonical interval supplier.",
    "The complete lower-frame result is retained with a reversible capture-free replacement of the generic row and width.",
    "The whole source-only lower guard result is reused without rerunning its scalar diagnostic or changing any carry bit.",
    "The S row is the second component of the same seven-step iterPairs computation.",
    "The canonical representation is transported from t-3 through seven steps to t+4 using the exact existing orbit identity.",
    "The three nongrowth clocks are transferred by finite-width carry congruence and two literal nongrowing next-column joins.",
    "The palindrome at t+7 is applied to the existing three-nongrowth iff at t+4.",
    "Every S coefficient, both source carries and both next-row carries are transported only at indices inside the known width.",
    "The reflected index is width minus one minus the column; no substituted backCarry index is asserted.",
    "The upper D-reflected-carry alternative is rejected using the actual low carry in the coefficient12 case and existing residue-three exclusions.",
    "D-back8=0 is concluded inside the proof rather than added as a caller or conclusion-side assumption.",
    "The actual guard at column8 discharges the frozen lower-guard implication, retaining all correlated R/Q bit restrictions.",
    "The R8=9 zero-boundary identity remains present; no remaining lower case is declared impossible.",
    "The imported audit expands the ordinary guard definition and applies all seven endpoint arguments explicitly.",
    "Independent lower581 and high132 authorities are bound as separate reused source reviews; the interval and new consumer remain source-only.",
    "No native execution, original acquisition, global graph search, source mutation or research-ref action occurs."
  ];
  const report={
    schema:"p196-cut-eight-actual-lower-author-review-v1",
    status:"PASS_AUTHOR_SOURCE_DATA_ONLY_UNCOMPILED",
    checks:checks.length,findings:findings.length,
    source:sourcePin,audit:auditPin,argument_count:sig.names.length,
    records:checks,finding_records:findings,dependency_status:I.dependency_status,
    actions:provenance.actions
  };
  return {source,audit,metadata,provenance,report};
};
