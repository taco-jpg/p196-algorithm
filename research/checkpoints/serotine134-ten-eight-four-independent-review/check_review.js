function checkReview(I,P,H) {
  const checks=[];
  const c=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pin=(a,b)=>a.bytes===b.bytes&&a.git_blob===b.git_blob&&a.sha256===b.sha256;
  const C=I.candidate_files,S=C["sources/TenEightFourObstruction.lean.txt"],A=C["sources/ImportedAudit.lean.txt"];
  const ds=P.declarations(S),by=Object.fromEntries(ds.map(x=>[x.name,x]));
  const pub=ds.filter(x=>!x.private&&x.kind==="theorem"),aud=P.auditExamples(A);
  const E="P196.Actual196NongrowthAdjacency.TenEightFourObstruction.actual196_ten_eight_four_impossible";
  c("exact source core",I.source_core==="ff43e5bcd946aefe8ad5928481e7f09acc92ff35");
  c("actual commit names source core",I.candidate_commit_metadata.sha===I.source_core);
  c("actual source commit has sole lookup parent",same(I.candidate_commit_metadata.parents.map(x=>x.sha),["d96b1a6e93a95d09718b627e1cfe4ffdbe201648"]));
  c("actual source tree",I.candidate_commit_metadata.tree.sha==="e13035cc72d48f3efef9c9fc28d859df63ba664c");
  c("complete candidate inventory",Object.keys(C).length===9);
  for(const [path,text]of Object.entries(C)){
    c("candidate full pin "+path,pin(H(text),I.candidate_pins[path]));
    const rb=I.candidate_readbacks.find(x=>x.path===path||x.path===I.prefix+"/"+path);
    c("candidate complete tree read "+path,!!rb&&rb.complete&&rb.actual_tree_bound);
  }
  c("source exact independent pin",pin(H(S),I.source_expected));
  c("audit exact independent pin",pin(H(A),I.audit_expected));
  c("all eighteen declarations in order",same(ds.map(x=>x.name),I.expected_declarations));
  c("seventeen private declarations",ds.filter(x=>x.private).length===17);
  c("one public theorem",pub.length===1&&pub[0].name==="actual196_ten_eight_four_impossible");
  c("public raw type exact",pub[0].raw_type===I.exact_expected_public_type);
  c("raw type 180 bytes",H(pub[0].raw_type).bytes===180);
  c("trimmed type 174 bytes",H(pub[0].raw_type.trim()).bytes===174);
  c("seven complete explicit callers",same(P.explicitArguments(pub[0].raw_type),I.expected_arguments));
  c("no supplied width or positive-time bound",!/[≤<>]/.test(pub[0].raw_type));
  c("all three actual coefficients",["columnSum d W 0 = 10","columnSum d W 1 = 8","columnSum d W 2 = 4"].every(x=>pub[0].raw_type.includes(x)));
  c("conclusion is False",pub[0].raw_type.trim().endsWith(": False"));
  c("audit one full literal example",aud.length===1&&aud[0].raw_type===pub[0].raw_type);
  c("audit full application in order",aud[0].body.trim()===E+" "+I.expected_arguments.join(" "));
  c("source exact direct imports",same([...S.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),I.expected_imports));
  c("audit imports candidate only",same([...A.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),["P196.Actual196NongrowthAdjacency.TenEightFourObstruction"]));
  for(const [label,text]of [["source",S],["audit",A]]){
    c(label+" namespace opening",/^open DecimalDigits FoldedDecimal Lychrel196$/m.test(text));
    c(label+" autoImplicit false",/^set_option autoImplicit false$/m.test(text));
    c(label+" asynchronous elaboration disabled",/^set_option Elab.async false$/m.test(text));
    c(label+" exact axiom-print endpoint",text.includes("#print axioms "+E));
    c(label+" no admission or native decision",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(text));
    c(label+" no linter relaxation",!/set_option\s+linter\./.test(text));
  }
  function balanced(t){
    const st=[],open="([{⟨",close=")]}⟩";
    for(const ch of t){if(open.includes(ch))st.push(ch);else if(close.includes(ch)&&st.pop()!==open[close.indexOf(ch)])return false;}
    return st.length===0;
  }
  for(const d of ds)c("balanced exact declaration header "+d.name,balanced(d.raw_type));
  c("balanced full audit header",balanced(aud[0].raw_type));
  c("no late finite table invocation",!/\b(lookupC|wordCode|FwdW3|late_prefix_mem|First228|PalStartsL)\b/.test(S));
  c("no pending template public import",!S.includes("import P196.Actual196NongrowthAdjacency.TenEightSeventeenAffineIncomingProfile"));
  c("no pending template public application",!S.includes("actual196_ten_eight_seventeen_affine_incoming_profile"));
  for(const [key,x]of Object.entries(I.external)){
    c("external full body pin "+key,pin(H(x.body),x.pin));
    c("external actual read pin "+key,pin(x.actual,x.pin)&&x.complete);
    c("external immutable origin "+key,typeof x.origin.commit==="string"&&/^[a-f0-9]{40}$/.test(x.origin.commit)&&typeof x.origin.path==="string");
  }
  for(const key of ["foundation","five_small_acceptance"]){
    const x=I.external[key],ch=x.path_binding.chain;
    c("fallback actual path terminal "+key,ch[ch.length-1].entry.sha===x.pin.git_blob&&ch[ch.length-1].entry.type==="blob");
    c("fallback exact path chain "+key,ch.every((x,i)=>i===ch.length-1||x.entry.sha===ch[i+1].tree));
    c("fallback historical Contents404 retained "+key,x.contents_error&&x.contents_error.isError);
  }
  const D=P.declarations(I.external.s_selector_source.body),R=JSON.parse(C["REUSE.json"]);
  c("ten literal donor declarations",R.literal_private_blocks.length===10);
  c("private donor is explicitly pending",R.private_donor.status==="REVIEWED_NATIVE_PENDING_DONOR_NOT_ACCEPTED_PUBLIC_PROVIDER");
  c("private donor public endpoint unused",R.private_donor.public_endpoint_not_used===true);
  for(const x of R.literal_private_blocks){
    const a=D.find(y=>y.name===x.name),b=by[x.name];
    c("literal whole donor equality "+x.name,!!a&&!!b&&a.whole===b.whole);
    c("literal donor digest "+x.name,!!b&&pin(H(b.whole),x));
    c("literal donor remains private "+x.name,!!a&&a.private&&b.private);
  }
  const providerKeys={five_small_incoming_cover:"five_small_source",two_ten_twelve_incoming_cover:"two_ten_source",previous_columns:"previous_columns_source",actual196_outer_one_tail:"global_source"};
  const providerTypes={};
  for(const [name,key]of Object.entries(providerKeys)){
    const d=P.declarations(I.external[key].body).find(x=>x.name===name);
    providerTypes[name]=d;
    c("provider public declaration "+name,!!d&&!d.private&&d.kind==="theorem");
    c("provider complete argument order "+name,!!d&&same(P.explicitArguments(d.raw_type),I.explicit_provider_arguments[name]));
  }
  for(const [sourceKey,auditKey,name]of [["five_small_source","five_small_audit","five_small_incoming_cover"],["two_ten_source","two_ten_audit","two_ten_twelve_incoming_cover"]]){
    const d=providerTypes[name],aa=P.auditExamples(I.external[auditKey].body);
    c("accepted literal imported provider type "+name,aa.some(x=>x.raw_type===d.raw_type));
  }
  for(const [key,sourceKey,auditKey,module]of [
    ["five_small_acceptance","five_small_source","five_small_audit","P196.Direct196Nongrowth.FiveSmallIncoming"],
    ["two_ten_acceptance","two_ten_source","two_ten_audit","P196.Direct196Nongrowth.TwoTenTwelveIncoming"]]){
    const a=JSON.parse(I.external[key].body),s=I.external[sourceKey],au=I.external[auditKey];
    c("saved accepted target module "+key,a.module===module&&a.status==="passed");
    c("saved accepted target source "+key,a.source.bytes===s.pin.bytes&&a.source.blob===s.pin.git_blob&&a.source.sha256===s.pin.sha256&&a.source_commit===s.origin.commit);
    c("saved accepted target audit "+key,a.imported_audit_source.bytes===au.pin.bytes&&a.imported_audit_source.blob===au.pin.git_blob&&a.imported_audit_source.sha256===au.pin.sha256);
    c("target-only scope retained "+key,a.verification_scope==="TARGET_ONLY"&&a.canonical_active_integration==="BLOCKED_SEPARATE_GATE_REQUIRED");
    c("same accepted object preserved "+key,a.same_object_preserved===true);
  }
  const ga=JSON.parse(I.external.global_acceptance.body),gp=I.external.global_source.pin;
  c("Global saved source digest",ga.source_bytes===gp.bytes&&ga.source_sha256===gp.sha256);
  c("Global three saved stages pass",ga.status==="STANDALONE_ACCEPTED_MODULE"&&ga.stage_receipts.length===3&&ga.stage_receipts.every(x=>x.status==="PASS"));
  c("Global no positive-time or width premise",!providerTypes.actual196_outer_one_tail.raw_type.includes("0 < t")&&!providerTypes.actual196_outer_one_tail.raw_type.includes("≤ W"));
  c("Global exact useful tail bound",providerTypes.actual196_outer_one_tail.raw_type.includes("columnSum d W 1 ≤ columnSum d W 2 + 2"));
  const pr=I.accepted_dependency_selected_row;
  c("previous-columns legacy source digest",pr.module==="P196.Direct196Overflow.ZeroGapASecondActual"&&pr.current_carrier_row.source.sha256===I.external.previous_columns_source.pin.sha256&&pr.current_carrier_row.source.bytes===6941);
  c("previous-columns legacy acceptance status",pr.current_carrier_row.acceptance_kind==="LEGACY_ORIGINAL_ACCEPTED"&&pr.current_carrier_row.new_proof_acceptance===false);
  c("previous-columns exact five arguments has positive clock only",providerTypes.previous_columns.raw_type.includes("(ht : 0 < t)")&&!providerTypes.previous_columns.raw_type.includes("100"));
  const F=P.declarations(I.external.foundation.body);
  const fd=n=>F.find(x=>x.name===n);
  c("Foundation exact two numeric bounds",fd("numeric196_width_bounds").raw_type.includes("K+11 ≤ 4*W ∧ 2*W ≤ K+7"));
  c("Foundation canonical width unique",fd("decimalLength_of_canonical").raw_type.includes(": decimalLength n = L"));
  c("Foundation full canonical admissibility",fd("canonical_admissible").raw_type.includes(": Admissible L (columnSum d L)"));
  c("Foundation symmetry exact index",fd("columnSum_symmetric").raw_type.includes("columnSum d L i = columnSum d L (L - 1 - i)"));
  c("Foundation nextWidth exact nongrowth branch",fd("nextWidth").body.includes("if carry q L = 0 then L else L + 1"));
  const need=(name,label,frags)=>c(label,frags.every(x=>by[name].body.includes(x)));
  for(const name of ["nongrowing_even_third","nongrowing_one_zero_third_two"]){
    c(name+" generic actual admissibility and L3",by[name].raw_type.includes("(ha : Admissible L p)")&&by[name].raw_type.includes("(hL : 3 ≤ L)"));
    need(name,name+" exact reflected quotient retained",["folded_carry_transition p L 2","rw [hi,hh2] at hback","carry_bounded p L ha.2.2.1 (L-3)"]);
    need(name,name+" exact low quotient retained",["carry p 3 = (p 2+carry p 2)/10 := rfl","rw [hl2] at hlow","carry_bounded p L ha.2.2.1 3"]);
    need(name,name+" SAME emission retained",["next_column_no_overflow p L 2","simp only [Nat.reduceAdd,hi,hout,hl2,hh2,Nat.add_zero] at he"]);
  }
  c("even-third no extra a bit premise",by.nongrowing_even_third.raw_type.includes("= 2*a")&&!by.nongrowing_even_third.raw_type.includes("a ≤"));
  c("middle zero result complete",by.nongrowing_one_zero_third_two.raw_type.includes("(hl2 : carry p 2 = 1)")&&by.nongrowing_one_zero_third_two.raw_type.trim().endsWith("p 2 = 0"));
  need("growing_third_below_delayed","growth delay joins same L minus2",["L-1-1 = L-2","folded_delay_update p L 1","folded_emission_overflow p L 2","rw [hd] at he"]);
  need("five_four_two_predecessor","accepted middle cover applied directly",["FiveSmallIncoming.five_small_incoming_cover","p L ha (by omega) h0 (Or.inr (Or.inr (Or.inl h1)))"]);
  need("five_four_two_predecessor","both middle NG second arms retained",["⟨hp10,he⟩ | ⟨hp12,he⟩","nongrowing_one_zero_third_two p L ha hL hng hl2 hh2 h2"]);
  need("five_four_two_predecessor","both middle growing arms retained",["⟨hpzero,hl2,hh1,he⟩ | ⟨hpnine,hl2,hhsame,he⟩","show 2 < 9 by decide","growing_third_below_delayed p L ha hL hg hsmall"]);
  need("two_twelve_zero_predecessor","accepted final cover applied directly",["TwoTenTwelveIncoming.two_ten_twelve_incoming_cover","p L ha (by omega) h0 (Or.inr h1)"]);
  need("two_twelve_zero_predecessor","both last nongrowth alternatives retained",["⟨hpfive,he⟩ | ⟨hpsix,he⟩","nongrowing_even_third p L 0 ha hL hng hl2 hh2 hzout"]);
  need("two_twelve_zero_predecessor","both last growth alternatives retained",["⟨hp8,hl2,hh1,he⟩ | ⟨hp17,hl2,hh1,he⟩ <;> omega"]);
  need("ten_eight_four_predecessor","first no-growth cells have correct exact coefficients",["ng_0_0_10","ng_s_second _ _ _ 0","nongrowing_even_third p L 2 ha hL hng hl2 hh2 hthird"]);
  need("ten_eight_four_predecessor","first growing reflected carry remains correlated",["high_transition p L 1","rw [hh1] at hback","growing_s_second (p 1) 0 (carry p (L-2))","hhigh hback"]);
  need("ten_eight_four_predecessor","first growing delayed third obstruction",["rw [h2,hp1]","growing_third_below_delayed p L ha hL hg hsmall"]);
  need("previous_wide","public previous_columns used without copied proof",["ZeroGapASecondActual.previous_columns k W d hk hc","canonical_admissible (orbit 196 (k-1)) r L hr","nextWidth (columnSum r L) L ≤ L+1","⟨r,L,hr,ha,by omega,hwidth,hcols⟩"]);
  c("wide predecessor retains complete join",by.previous_wide.raw_type.includes("∀ i : Nat, i < W →")&&by.previous_wide.raw_type.includes("nextColumns (columnSum r L) L i = columnSum d W i"));
  need(pub[0].name,"all-times numeric bounds applied to exact current row",["numeric196_width_bounds k","have hWV : W = V","decimalLength_of_canonical (orbit 196 k) d W hcanon","have hW3 : 3 ≤ W","have hk3 : 3 ≤ k"]);
  need(pub[0].name,"width3 and width4 reflection branches explicit",["by_cases hthree : W = 3","columnSum_symmetric d W 0","rw [hi,h0,h2] at hs","by_cases hfour : W = 4","columnSum_symmetric d W 1","rw [hi,h1,h2] at hs"]);
  for(const [row,width,canon,calls,target]of [
    ["r","L","hr","previous_wide k W d (by omega) hcanon hW5","ten_eight_four_predecessor"],
    ["s","M","hs","previous_wide (k-1) W r (by omega) hr hW5","five_four_two_predecessor"],
    ["u","N","hu","previous_wide (k-2) W s (by omega) hs hW5","two_twelve_zero_predecessor"]]){
      need(pub[0].name,"actual predecessor call for "+row,[calls,target+" (columnSum "+row+" "+width+") "+width]);
      need(pub[0].name,"same width identification for "+row,["have h"+width+"W : "+width+" = W","subst "+width]);
  }
  for(const [join,prior]of [["hcolsR","h"],["hcolsS","hr"],["hcolsU","hs"]])
    for(const n of [0,1,2])need(pub[0].name,"exact transitive column "+join+" "+n,["(("+join+" "+n+" (by omega)).trans "+prior+n+")"]);
  need(pub[0].name,"two canonical clocks normalized explicitly",["have htime2 : (k-1)-1 = k-2","rw [htime2] at hs","have htime3 : (k-2)-1 = k-3","rw [htime3] at hu"]);
  need(pub[0].name,"terminal Global is SAME actual u",["Actual196OuterOneGlobal.actual196_outer_one_tail","(k-3) u W hu hu0","have hpositive : 0 < columnSum u W 1","(htail.2.2.2 hpositive).1","rw [hu1,hu2] at hbound"]);
  c("author result reproduced exactly and kept separate",I.current_author_reproduction.serialized_equal&&I.current_author_reproduction.result.checks_passed===34&&I.current_author_reproduction.result.checks_failed===0);
  c("source remains explicitly uncompiled",I.source_status==="UNCOMPILED_NATIVE_PENDING");
  c("review operations stay source-only",Object.values(I.operations).every(x=>x===0));
  c("shared prior symbolic correction preserved",I.shared_contribution.communication_correction.original_wrong_middle_array==="low0000/reflected0001"&&I.shared_contribution.communication_correction.correct_middle_array==="low0010/reflected0101");
  return {schema:"p196-r134-ten-eight-four-independent-source-checks-v1",status:checks.every(x=>x.pass)?"PASS":"BLOCKED",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,source:H(S),audit:H(A),native_compiled:false,scalar_runs:0,accepted_proof_reexecutions:0};
}
