function checkNongrowingReview(input,H) {
  const checks=[]; const test=(name,pass)=>checks.push({name,pass:!!pass});
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pin=(s,p)=>{const g=H(s);return g.bytes===p.bytes&&g.sha256===p.sha256&&g.git_blob===(p.git_blob??p.git_blob_sha1);};
  const I=input.author, F=I.files, S=F.source.content, A=F.audit.content;
  const mod="P196.Actual196NongrowthAdjacency.ThreeTenFourteenFiveNineNongrowingSelection";
  const ep="actual196_three_ten_fourteen_five_nine_nongrowing_selection", full=mod+"."+ep;
  const par="actual196_three_ten_fourteen_growing_bit_zero_fourths";
  const raw=(s,n)=>{const a=s.indexOf(n)+n.length,b=s.indexOf(":= by",a);if(a<n.length||b<0)throw Error("Missing declaration "+n);return s.slice(a,b);};
  const T=raw(S,"theorem "+ep),AT=raw(A,"\nexample"),PT=raw(F.parent_source.content,"theorem "+par);
  const oldFrame="      ((carry (columnSum r7 N7) N7 = 0 ∧ N7 = (M-1) ∧";
  const newFrame="      carry (columnSum r7 N7) N7 = 0 ∧\n"+oldFrame;
  test("exact current module",I.candidate.module===mod);
  for(const [name,f] of Object.entries(F)) {
    test("whole body pin "+name,pin(f.content,f.pin));
    const p=input.actual_paths.find(x=>x.key===name);
    test("actual immutable path "+name,p&&p.commit===f.binding.commit&&p.path===f.binding.path&&p.leaf.sha===f.pin.git_blob&&p.leaf.size===f.pin.bytes&&p.leaf.mode==="100644");
  }
  for(const [sha,old] of Object.entries(I.commit_records)){
    const cur=input.actual_commits[sha];
    test("actual commit parents and tree "+sha,cur?.sha===sha&&cur.tree.sha===old.tree.sha&&same(cur.parents.map(x=>x.sha),old.parents.map(x=>x.sha)));
  }
  test("source pair directly extends reviewed parent",same(input.actual_commits[I.candidate.source_commit].parents.map(x=>x.sha),["620cc9951b476c11bf0dd8c76eafa6ccce2aafb7"]));
  test("candidate source authority",I.candidate.source_commit==="e632d07a308126c984793fafeb13c0d225ca4a2a"&&F.source.binding.commit===I.candidate.source_commit&&F.audit.binding.commit===I.candidate.source_commit);
  test("current raw complete type pin",pin(T,I.candidate.type_pin)&&H(T).bytes===16463);
  test("complete imported audit equals source byte for byte",AT===T);
  test("complete parent type length",H(PT).bytes===16422);
  test("unique current strengthened branch",T.split(newFrame).length===2);
  test("unique parent branch",PT.split(oldFrame).length===2);
  test("exact complete parent type inverse",T.replace(newFrame,oldFrame)===PT);
  test("41-byte extension only",H(T).bytes-H(PT).bytes===41);
  test("nine exact audit callers",A.includes("  exact "+full+" k W a d ha hcanon h0 h1 h2\n"));
  test("single complete public declaration",(S.match(/^theorem /gm)||[]).length===1);
  test("single imported example",(A.match(/^example\b/gm)||[]).length===1);
  test("no synthetic constants, unsafe axioms, proof holes or oracle",![S,A].some(x=>/\b(sorry|admit|native_decide|axiom|unsafe|opaque)\b/.test(x.replace(/\/-[\s\S]*?-\//g,""))));
  test("two exact direct imports",same((S.match(/^import .+$/gm)||[]),["import P196.Foundations.LychrelDigitSums","import P196.Actual196NongrowthAdjacency.ThreeTenFourteenGrowingBitZeroFourthProfile"]));
  test("single audit import",same((A.match(/^import .+$/gm)||[]),["import "+mod]));
  for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]) test("unchanged strict option "+option,[S,A].every(x=>x.includes("set_option "+option+"\n")));
  test("source axioms name resolves in exact namespace",S.includes("namespace "+mod+"\n")&&S.includes("#print axioms "+ep+"\n")&&S.trimEnd().endsWith("end "+mod));
  test("audit axiom command fully qualified",A.includes("#print axioms "+full+"\n"));
  const wrapper=S.slice(S.indexOf(":= by",S.indexOf("theorem "+ep)),S.indexOf("#print axioms",S.indexOf("theorem "+ep)));
  test("one parent call with original nine callers",wrapper.split("ThreeTenFourteenGrowingBitZeroFourthProfile."+par).length===2&&wrapper.includes("      k W a d ha hcanon h0 h1 h2\n"));
  test("same retained branch and witnesses",wrapper.includes("hbranch14 hu0 he1")&&wrapper.includes("obtain ⟨r7,N7,hcanR7,hadmR7,hN4,hnextR7,hjoinR7,hcases7⟩ := htail7"));
  test("nongrowing arm preserves original disjunction",wrapper.includes("exact ⟨hng7.1,Or.inl hng7⟩"));
  test("growing arm uses same forward rows",wrapper.includes("(M-1) M (columnSum s14 (M-1)) (columnSum r14 (M-1))")&&wrapper.includes("(columnSum q14 M)")&&wrapper.includes("(hjoinS14 3 (by omega)) (hjoinR14 3 (by omega)) hTlo hThi"));
  test("no new orbit row chosen in wrapper",!/\b(Classical\.choose|canonical_exists|previous_canonical)\b/.test(wrapper));
  test("all unaffected alternatives returned literally",wrapper.includes("hcases,hbranch9,?_,hbranch8"));
  const helper=S.slice(S.indexOf("private theorem same_forward_fourth_contradiction"),S.indexOf("\ntheorem "+ep));
  test("one private contradiction helper",(S.match(/^private theorem /gm)||[]).length===1);
  for(const key of ["folded_delay_update","folded_emission_overflow","carry_bounded","folded_carry_transition","next_column_no_overflow"]){
    const p=F.foundation.content.indexOf("theorem "+key+" "),q=F.foundation.content.indexOf(":= by",p);
    test("actual foundation complete API "+key,p>=0&&q>p&&F.foundation.content.slice(p,q).trimEnd()===I.foundation_apis[key]);
    test("helper uses reviewed API "+key,helper.includes(key+" "));
  }
  test("private hypotheses retain physical widths and admissibility",helper.includes("(hL : 4 ≤ L) (hLW : L+1 = W)")&&helper.includes("(haS : Admissible L s) (haR : Admissible L r)")&&helper.includes("(haQ : Admissible W q)"));
  test("private hypothesis requires both fourth bounds",helper.includes("(hsLower : 5 ≤ s 3) (hsUpper : s 3 ≤ 9)"));
  test("low fourth zero is derived",helper.includes("have hsLow4 : carry s 4 = 0 := by omega"));
  test("forward emission gives middle lower bound",helper.includes("have hrLower : 10 ≤ r 3 := by omega"));
  test("middle physical upper bound retained",helper.includes("have hrUpper := haR.2.2.1 3 (by omega)"));
  test("middle reflected carry one is derived",helper.includes("have hrHigh3 : carry r (L-3) = 1 := by omega"));
  test("correct delayed column index",helper.includes("have hdelayIndex : L-1-2 = L-3 := by omega")&&helper.includes("folded_delay_update r L 2"));
  test("modulo reduction justified by middle bounds",helper.includes("have hrMod : (r 3+1)%10+9 = r 3 := by omega"));
  test("final reflected zero contradicts positive quotient",helper.includes("have hqLower : 10 ≤ q 3")&&helper.includes("rw [hqHigh3] at hqHigh\n  omega"));
  const P=JSON.parse(F.parent_review.content);
  test("parent current source review pass but native pending",P.status==="SOURCE_API_PASS_NATIVE_PENDING"&&P.checks_failed===0&&P.native_acceptance===false);
  test("parent source exact",P.source.sha256===F.parent_source.pin.sha256&&P.source.git_blob===F.parent_source.pin.git_blob);
  test("parent audit exact",P.audit.sha256===F.parent_audit.pin.sha256&&P.audit.git_blob===F.parent_audit.pin.git_blob);
  test("parent whole public type retained",Object.values(P.raw_public_types).includes(PT));
  const U=JSON.parse(F.foundation_custody.content);
  const providers=Array.isArray(U.providers)?U.providers:Object.values(U.providers);
  const foundation=providers.find(x=>x.module==="P196.Foundations.LychrelDigitSums");
  test("accepted foundation custody source",foundation&&foundation.source.sha256===F.foundation.pin.sha256&&foundation.source.bytes===F.foundation.pin.bytes);
  test("accepted foundation existing key preserved",foundation&&foundation.accepted_key==="24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7");
  test("accepted foundation object pin preserved",foundation&&foundation.object.bytes===13922984&&foundation.object.sha256==="a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4");
  test("no accepted proof execution or object-body input",Object.keys(F).every(k=>!/\b(log|terminal|object|archive)\b/.test(k)));
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-nongrowing-independent-checks-v1",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,qualification:"Independent whole-source/API and immutable-data checks in JavaScript. No Lean parsing, elaboration, proof execution or original-evidence parsing."};
}
