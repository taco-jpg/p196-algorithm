function checkSevenSixNineReview(E,H,L,named){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),P=s=>JSON.parse(s);
 const S=E.current.source.text,A=E.current.audit.text,old=E.original_source_record.text;
 const ds=L.declarationList(S),ods=L.declarationList(old),pub=ds.filter(x=>!x.private),aud=L.auditList(A);
 const mod="P196.Actual196NongrowthAdjacency.SevenSixNineIncomingProfile",name="actual196_seven_six_nine_incoming_profile",ep=mod+"."+name;
 let expected=old;for(const i of [1,2]){const t="    have ht := high_transition p L "+i+" hp (by omega)\n";add("unique original normalization site "+i,expected.split(t).length===2);expected=expected.replace(t,t+"    simp only [Nat.reduceAdd] at ht\n");}
 add("current source is exactly the two requested preventive lines",S===expected);
 add("exact inverse restores complete original source",S.replaceAll("    simp only [Nat.reduceAdd] at ht\n","")===old);
 add("audit remains completely unchanged",A===E.original_audit_record.text);
 for(const [role,t] of [["source",S],["audit",A]]){
  const r=E.current[role],p=H(t);
  add("current whole "+role+" three-way pin",p.bytes===r.bytes&&p.sha256===r.sha256&&p.git_blob===r.git_blob);
  add("current "+role+" actual tree entry",r.binding.entry.sha===p.git_blob&&r.binding.entry.size===p.bytes&&r.metadata.sha===r.commit);
 }
 add("current source and audit share declared paired origin",E.current.source.commit===E.current.audit.commit&&E.current.source.commit===E.current.source_origin);
 add("all current declaration names preserved",eq(ds.map(x=>x.name),ods.map(x=>x.name))&&ds.length===11);
 for(const d of ds){const o=ods.find(x=>x.name===d.name);add("exact declaration type retained "+d.name,d.raw_type===o.raw_type);if(d.name!=="growing_seven_six_nine_profile")add("complete nonchanged declaration retained "+d.name,d.whole===o.whole);}
 add("one public theorem",pub.length===1&&pub[0].name===name);
 add("one literal imported audit",aud.length===1&&aud[0].raw_type===pub[0].raw_type);
 add("seven unchanged original callers",eq(L.binderInfo(pub[0].raw_type).arguments,["k","W","d","hcanon","h0","h1","h2"]));
 add("exact audit application",aud[0].body.trim()==="by\n  exact "+ep+" k W d hcanon h0 h1 h2");
 add("public raw characters 829 and trimmed characters 823",pub[0].raw_type.length===829&&pub[0].raw_type.trim().length===823);
 add("public raw UTF-8 bytes 881 and trimmed UTF-8 bytes 875",H(pub[0].raw_type).bytes===881&&H(pub[0].raw_type.trim()).bytes===875);
 add("only three declared imports",eq(S.split(/\r?\n/).filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),["P196.Foundations.LychrelDigitSums","P196.Direct196Overflow.ZeroGapASecondActual","P196.Actual196NongrowthAdjacency.SevenSixElevenAffineIncomingProfile"]));
 add("audit imports only current target",eq(A.split(/\r?\n/).filter(x=>x.startsWith("import ")),["import "+mod]));
 for(const [role,text] of [["source",S],["audit",A]]){
  for(const line of ["open DecimalDigits FoldedDecimal Lychrel196","set_option autoImplicit false","set_option Elab.async false"])add(role+" standalone scope and strict option "+line,text.includes(line));
  add(role+" exact full axiom-print endpoint",eq([...text.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[ep]));
  add(role+" no proof holes or unchecked declarations",!/\b(sorry|admit|native_decide|implemented_by|unsafe)\b|^\s*(axiom|opaque)\s|skipKernelTC/m.test(L.masked(text)));
 }
 const donor=L.declarationList(E.generic_source.text),helpers=["NgCell","ng_cell","GrowingHead","growing_head","growing_emission","high_transition","growing_head_small","ng_zero_zero","ng_zero_one_up_to_eight"];
 add("accepted generic donor whole source pin",H(E.generic_source.text).git_blob==="927aaedf22aac3bd7096c59d221ecf33b96a247b");
 for(const n of helpers){add("literal accepted donor declaration "+n,ds.find(x=>x.name===n)?.whole===donor.find(x=>x.name===n)?.whole);add("reused donor stays private "+n,ds.find(x=>x.name===n)?.private===true);}
 const ga=P(E.generic_acceptance.text),gr=ga.accepted.find(x=>x.module==="P196.Actual196NongrowthAdjacency.TwoElevenThirteenAffineIncomingProfile");
 add("generic saved receipt exact original pin",H(E.generic_acceptance.text).git_blob==="6df4710414373273db2c9995edae71502683e038");
 add("generic accepted source exact",gr.source_sha256===H(E.generic_source.text).sha256&&gr.source_bytes===H(E.generic_source.text).bytes);
 add("generic original three PASS stages",gr.stage_receipts.length===3&&gr.stage_receipts.every(x=>x.status==="PASS"));
 add("generic actual original run identity",ga.identity.run_id===52032726183&&ga.identity.job_id===160882818613&&ga.identity.head==="9295608625cc9bcc28b0ab5e97631dbebcbda549"&&ga.identity.run_attempt===1);
 add("generic saved accepted partition",ga.checks_failed===0&&ga.verified_accepted_modules.includes(gr.module));
 const sr=P(E.supplier_record.text),supplier=L.declarationList(E.supplier_source.text).find(x=>x.name==="actual196_three_thirteen_impossible");
 add("accepted public supplier whole source pin",H(E.supplier_source.text).git_blob==="a89d6eef405acfa7dd6f422e324b579de84911b0");
 add("saved accepted supplier record pin",H(E.supplier_record.text).git_blob==="664b0cca601095cc05170088d7655750178dac64");
 add("supplier compiled identical source",sr.source_sha256===H(E.supplier_source.text).sha256&&sr.source_bytes===H(E.supplier_source.text).bytes);
 add("supplier selected three original PASS stages",sr.stage_receipts.length===3&&sr.stage_receipts.every(x=>x.status==="PASS")&&sr.status==="STANDALONE_ACCEPTED_MODULE");
 add("supplier full-two endpoint record retained",sr.explicit_imported_types===2&&sr.endpoints.length===2&&sr.endpoints.includes("P196.Actual196NongrowthAdjacency.SevenSixElevenAffineIncomingProfile.actual196_three_thirteen_impossible"));
 add("supplier original eight callers",eq(L.binderInfo(supplier.raw_type).arguments,["k","W","d","hk","hcanon","hW","h0","h1"]));
 for(const t of ["(hk : 0 < k)","(hW : 5 ≤ W)","columnSum d W 0 = 3","columnSum d W 1 = 13",": False"])add("supplier exact premise "+t,supplier.raw_type.includes(t));
 add("supplier existing object identity retained without read",sr.object.bytes===1467696&&sr.object.sha256==="07190bf6519402e0e6d1057db5004d21b5d84d590b205b064dae08a3b3a2fcfe");
 add("supplier original source head retained",sr.source_commit==="69d3144b6272c143248d405166be63b25fd41235");
 for(const [epn,ax] of Object.entries(sr.observed_axioms))add("saved supplier allowed axiom set "+epn,eq([...ax].sort(),["Classical.choice","Quot.sound","propext"]));
 const legacy=P(E.legacy_acceptance_text),frow=legacy.coverage.find(x=>x.module==="P196.Foundations.LychrelDigitSums"),zrow=legacy.coverage.find(x=>x.module==="P196.Direct196Overflow.ZeroGapASecondActual");
 const fp=H(E.foundation_source.text),zp=H(E.zero_gap_source_blob.text);
 add("Foundation complete source identity",fp.bytes===218799&&fp.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
 add("Foundation matches accepted existing source",frow.files.some(f=>f.path.endsWith(".lean")&&f.bytes===fp.bytes&&f.sha256===fp.sha256));
 add("ZeroGap complete source identity",zp.bytes===6941&&zp.git_blob==="0627fd8413ed702cf77112898a4be969d1be6e7b");
 add("ZeroGap matches accepted existing source",zrow.files.some(f=>f.path.endsWith(".lean")&&f.bytes===zp.bytes&&f.sha256===zp.sha256));
 add("ZeroGap exact accepted key matches provider record",zrow.accepted_kernel_key===E.zero_gap_provider.accepted_key&&zrow.accepted_kernel_key==="25c3bef4d0864e0b7f35f77d4c14766535a51304a265131b56723469a6aff69e");
 add("ZeroGap source matches retained provider union",E.zero_gap_provider.source.bytes===zp.bytes&&E.zero_gap_provider.source.sha256===zp.sha256&&E.zero_gap_provider.source.git_blob===zp.git_blob);
 const previous=named(E.zero_gap_source_blob.text,"previous_columns").raw_type;
 for(const frag of ["(ht : 0 < t)","Canonical (orbit 196 t) d L","Canonical (orbit 196 (t - 1)) e K","nextWidth (columnSum e K) K = L","∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i"])add("accepted SAME predecessor interface "+frag,previous.includes(frag));
 for(const [n,frags] of Object.entries({numeric196_width_bounds:["K+11 ≤ 4*W","2*W ≤ K+7"],decimalLength_of_canonical:["Canonical n d L","decimalLength n = L"],columnSum_symmetric:["columnSum d L i = columnSum d L (L - 1 - i)"],canonical_admissible:["Canonical n d L","Admissible L (columnSum d L)"],carry_bounded:["q i ≤ 18","i ≤ L → carry q i ≤ 1"]})){
  const type=named(E.foundation_source.text,n).raw_type;for(const f of frags)add("accepted Foundation interface "+n+": "+f,type.includes(f));
 }
 const publicBody=pub[0].body;
 const publicFragments=[
  "DecimalWidthGrowth.numeric196_width_bounds k","have hVW : V = W","DecimalQuantitativeMass.decimalLength_of_canonical",
  "have hloW : k + 11 ≤ 4 * W","have hhiW : 2 * W ≤ k + 7","have hW3 : 3 ≤ W",
  "by_cases hw3 : W = 3","columnSum_symmetric d W 0","by_cases hw4 : W = 4","columnSum_symmetric d W 1",
  "have hW5 : 5 ≤ W","have hk3 : 3 ≤ k","have hk : 0 < k",
  "Direct196Overflow.ZeroGapASecondActual.previous_columns\n      k W d hk hcanon",
  "let p : Nat → Nat := columnSum r L","NormalizationBridge.canonical_admissible\n      (orbit 196 (k-1)) r L hcanR",
  "have hwidthP : nextWidth p L = W := hwidth","have hstep : nextWidth p L ≤ L+1","have hL : 4 ≤ L",
  "by_cases hng : carry p L = 0","have hLW : L = W","p 0 = 3 ∧ carry p 1 = 0 ∧ carry p (L-1) = 1",
  "p 1 = 13 ∧ carry p 2 = 1 ∧ carry p (L-2) = 0",
  "SevenSixElevenAffineIncomingProfile.actual196_three_thirteen_impossible\n          (k-1) L r (by omega) hcanR (by omega) hn0.1 hn1.1",
  "have hLW : L+1 = W","growing_seven_six_nine_profile p L hp hL hg he0 he1 he2",
  "have hW8 : 8 ≤ W","have hk9 : 9 ≤ k","hcanR, hp, hwidthP, hcolumns"
 ];
 for(const f of publicFragments)add("public proof transport "+f,publicBody.includes(f));
 const result=L.binderInfo(pub[0].raw_type).result;
 const fields=[
  "8 ≤ W","9 ≤ k","∃ (r : Nat → Nat) (L : Nat)","L+1 = W","7 ≤ L",
  "Canonical (orbit 196 (k-1)) r L","Admissible L (columnSum r L)",
  "nextWidth (columnSum r L) L = W","∀ i, i < W →\n        nextColumns (columnSum r L) L i = columnSum d W i",
  "carry (columnSum r L) L = 1","columnSum r L 0 = 16","columnSum r L 1 = 9","columnSum r L 2 = 9",
  "carry (columnSum r L) 0 = 0","carry (columnSum r L) 1 = 1","carry (columnSum r L) 2 = 1","carry (columnSum r L) 3 = 1",
  "carry (columnSum r L) (L-1) = 0","carry (columnSum r L) (L-2) = 0","carry (columnSum r L) (L-3) = 0"
 ];
 for(const f of fields)add("exact returned predicate "+f,result.includes(f));
 add("nineteen full result conjuncts retained",L.fields(pub[0].raw_type).length===19);
 const g=ds.find(x=>x.name==="growing_seven_six_nine_profile").body;
 const growthFragments=[
  "have hp0' : p 0 = 16","have hres1 : (16+carry p (L-1))%10 = 6+carry p (L-1)",
  "rw [h1, hres1] at he1","have hp1 : p 1 = 9","have hh1 : carry p (L-1) = 0",
  "have hl2 : carry p 2 = 1","have hh2 : carry p (L-2) = 0",
  "have ht := high_transition p L 1 hp (by omega)\n    simp only [Nat.reduceAdd] at ht\n    rw [hh1, hp1] at ht",
  "change nextColumns p L 2 =\n    (p 2 + carry p 2)%10 + (p 1 + carry p (L-2))%10 at he2",
  "rw [h2, hl2, hp1, hh2] at he2","have hp2 : p 2 = 9","have hl3 : carry p 3 = 1","have hh3 : carry p (L-3) = 0",
  "have ht := high_transition p L 2 hp (by omega)\n    simp only [Nat.reduceAdd] at ht\n    rw [hh2, hp2] at ht",
  "by_cases hfour : L = 4","have hcut : L-1 = 3","rw [hcut, hl3] at hc",
  "by_cases hfive : L = 5","have heven := hp.2.2.2.2 2 (by omega) (by omega)","rw [hp2] at heven",
  "by_cases hsix : L = 6","have hcut : L-3 = 3","exact ⟨hL7, hp0', hp1, hp2, hl1, hl2, hl3, hh1, hh2, hh3⟩"
 ];
 for(const f of growthFragments)add("new growing proof inspection boundary "+f,g.includes(f));
 const oldAuthor=P(E.original_author_files["AUTHOR_CHECK_RESULT.json"]);
 add("old 72 author checks retained only as historical",oldAuthor.checks_passed===72&&oldAuthor.checks_failed===0&&oldAuthor.source_commit==="86fc0361759f535463702464d2ece7b681d7e0fd");
 add("old 228-case enumeration explicitly not rerun",E.historical_author_check_qualification.current_review_reran_author_checker===false&&E.historical_author_check_qualification.local_equation_assignments===228);
 add("review operation counters all zero",Object.values(E.review_operations).every(x=>x===0));
 add("current all-times target is fixed third nine",L.binderInfo(pub[0].raw_type).parameter_text.includes("(h2 : columnSum d W 2 = 9)")&&!L.binderInfo(pub[0].raw_type).parameter_text.includes("hk :")&&!L.binderInfo(pub[0].raw_type).parameter_text.includes("hW :"));
 return {schema:"p196-seven-six-nine-independent-checks-v1",status:checks.every(x=>x.pass)?"SOURCE_STATIC_PASS_NATIVE_PENDING":"BLOCKED",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,module:mod,endpoints:[ep],native_acceptance:false,scalar_enumeration_rerun:false,author_historical_checks:72};
}
