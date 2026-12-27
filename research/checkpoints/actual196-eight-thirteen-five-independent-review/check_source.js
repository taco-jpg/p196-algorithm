function checkEightThirteenFive(E,H,L,named){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const S=E.current_source.text,A=E.current_audit.text,O=E.original_source.text,ds=L.declarationList(S),old=L.declarationList(O),pub=ds.filter(x=>!x.private),aud=L.auditList(A);
 const mod="P196.Actual196NongrowthAdjacency.EightThirteenFiveIncomingProfile",ep=mod+".actual196_eight_thirteen_five_incoming_profile",f=E.preventive_finding;
 ck("current actual source origin",E.current_metadata.sha==="0a5767d92c10e7ed999433fd97171acde3867bc7");
 ck("current actual source tree",E.current_metadata.tree.sha==="73eed3f5b0293b81130692c435fceb4290d1c981");
 ck("current sole original source parent",eq(E.current_metadata.parents.map(x=>x.sha),[E.original_pair.sha]));
 ck("original pair actual root author parent",eq(E.original_pair.parents.map(x=>x.sha),[E.source_author_parent.sha]));
 ck("original exact two source additions",E.original_delta.length===2&&E.original_delta.every(x=>x.status==="added"));
 ck("current exact source modification plus qualification",E.current_delta.length===2&&E.current_delta.filter(x=>x.status==="modified").length===1&&E.current_delta.filter(x=>x.status==="added").length===1);
 ck("original source exact pin",H(O).bytes===14437&&H(O).git_blob==="d5a6a3cace9bf9b273d5696de831cebb099236e0");
 ck("current source exact pin",H(S).bytes===14474&&H(S).git_blob==="90a0fccf25a0eee85ebf42f6e0961c581af0f504"&&H(S).sha256==="19415941c7a3a6ed81713f51371e0d7c7e9c29ea1528ce2ad64df3d517a4a4e7");
 ck("unique exact preventive frame",O.split(f.before).length===2&&S.split(f.after).length===2);
 ck("whole source forward and inverse",O.replace(f.before,f.after)===S&&S.replace(f.after,f.before)===O);
 ck("exact thirty-seven byte correction",H(S).bytes-H(O).bytes===37);
 ck("whole audit unchanged",A===E.original_audit.text&&H(A).bytes===2015&&H(A).git_blob==="fd471fe94157e44b0b749519db3516647b25eab1");
 for(const role of ["source","audit"]){const r=E["current_"+role];ck("current "+role+" full pin",H(r.text).bytes===r.bytes&&H(r.text).sha256===r.sha256&&H(r.text).git_blob===r.git_blob);ck("current "+role+" actual path binding",r.commit===E.current_metadata.sha&&r.binding.entry.sha===r.git_blob&&r.binding.entry.size===r.bytes);}
 ck("thirteen declaration identities",ds.length===13&&eq(ds.map(x=>x.name),old.map(x=>x.name)));
 for(const x of ds){const o=old.find(y=>y.name===x.name);ck("unchanged declaration type "+x.name,x.raw_type===o.raw_type);if(x.name!=="image_seventeen_fourteen_zero_impossible")ck("unchanged complete declaration "+x.name,x.whole===o.whole);}
 ck("one public theorem",pub.length===1&&pub[0].name==="actual196_eight_thirteen_five_incoming_profile");
 ck("one complete literal audit",aud.length===1&&aud[0].raw_type===pub[0].raw_type);
 ck("seven original callers",eq(L.binderInfo(pub[0].raw_type).arguments,["k","W","d","hcanon","h0","h1","h2"]));
 ck("literal audit application",aud[0].body.trim()==="by\n  exact "+ep+" k W d hcanon h0 h1 h2");
 ck("raw and trimmed character lengths",pub[0].raw_type.length===1449&&pub[0].raw_type.trim().length===1443);
 ck("raw and trimmed UTF8 byte lengths",H(pub[0].raw_type).bytes===1553&&H(pub[0].raw_type.trim()).bytes===1547);
 ck("two accepted direct imports",eq(S.split(/\r?\n/).filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),["P196.Foundations.LychrelDigitSums","P196.Direct196Overflow.ZeroGapASecondActual"]));
 ck("audit imports only reviewed module",eq(A.split(/\r?\n/).filter(x=>x.startsWith("import ")),["import "+mod]));
 for(const [role,text] of [["source",S],["audit",A]]){
  for(const t of ["open DecimalDigits FoldedDecimal Lychrel196","set_option autoImplicit false","set_option Elab.async false"])ck(role+" standalone scope "+t,text.includes(t));
  ck(role+" exact printed endpoint",eq([...text.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[ep]));
  ck(role+" no holes or unchecked declarations",!(/\b(sorry|admit|native_decide|implemented_by|unsafe)\b|^\s*(axiom|opaque)\s|skipKernelTC/m.test(L.masked(text))));
 }
 const donor=L.declarationList(E.generic_source.text),helpers=["NgCell","ng_cell","GrowingHead","growing_head","growing_emission","high_transition","growing_head_small","ng_zero_zero","ng_zero_one_up_to_eight"];
 ck("complete accepted donor source pin",H(E.generic_source.text).git_blob==="927aaedf22aac3bd7096c59d221ecf33b96a247b");
 for(const n of helpers){const got=ds.find(x=>x.name===n);ck("literal accepted helper "+n,got.whole===donor.find(x=>x.name===n).whole);ck("private reused helper "+n,got.private===true);}
 const accepted=JSON.parse(E.generic_acceptance.text),record=accepted.accepted.find(x=>x.module==="P196.Actual196NongrowthAdjacency.TwoElevenThirteenAffineIncomingProfile");
 ck("saved donor receipt exact",H(E.generic_acceptance.text).git_blob==="6df4710414373273db2c9995edae71502683e038");
 ck("accepted donor source bytes and digest",record.source_bytes===H(E.generic_source.text).bytes&&record.source_sha256===H(E.generic_source.text).sha256);
 ck("accepted donor full three PASS stages",record.stage_receipts.length===3&&record.stage_receipts.every(x=>x.status==="PASS"));
 ck("saved donor original identity",accepted.identity.run_id===52032726183&&accepted.identity.job_id===160882818613&&accepted.identity.run_attempt===1);
 const legacy=JSON.parse(E.legacy_acceptance.text),fr=legacy.coverage.find(x=>x.module==="P196.Foundations.LychrelDigitSums"),zr=legacy.coverage.find(x=>x.module==="P196.Direct196Overflow.ZeroGapASecondActual"),fp=H(E.foundation_source.text),zp=H(E.zero_gap_source_blob.text);
 ck("complete Foundation source pin",fp.bytes===218799&&fp.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
 ck("Foundation matches accepted source",fr.files.some(x=>x.path.endsWith(".lean")&&x.bytes===fp.bytes&&x.sha256===fp.sha256));
 ck("complete ZeroGap source pin",zp.bytes===6941&&zp.git_blob==="0627fd8413ed702cf77112898a4be969d1be6e7b");
 ck("ZeroGap matches accepted source",zr.files.some(x=>x.path.endsWith(".lean")&&x.bytes===zp.bytes&&x.sha256===zp.sha256));
 ck("ZeroGap accepted key matches retained provider",zr.accepted_kernel_key===E.zero_gap_provider.accepted_key&&zr.accepted_kernel_key==="25c3bef4d0864e0b7f35f77d4c14766535a51304a265131b56723469a6aff69e");
 ck("ZeroGap provider complete source matches",E.zero_gap_provider.source.bytes===zp.bytes&&E.zero_gap_provider.source.sha256===zp.sha256&&E.zero_gap_provider.source.git_blob===zp.git_blob);
 const previous=named(E.zero_gap_source_blob.text,"previous_columns").raw_type;
 for(const t of ["(ht : 0 < t)","Canonical (orbit 196 t) d L","Canonical (orbit 196 (t - 1)) e K","nextWidth (columnSum e K) K = L","∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i"])ck("exact previous_columns contract "+t,previous.includes(t));
 for(const [n,items] of Object.entries({numeric196_width_bounds:["K+11 ≤ 4*W","2*W ≤ K+7"],decimalLength_of_canonical:["Canonical n d L","decimalLength n = L"],canonical_admissible:["Canonical n d L","Admissible L (columnSum d L)"],next_column_overflow_outer:["nextColumns q L 0 + 10 * carry q 1 = q 0 + 1"],folded_carry_transition:["carry q (i + 1) = (q i + carry q i) / 10"],columnSum_symmetric:["columnSum d L i = columnSum d L (L - 1 - i)"]})){
  const t=named(E.foundation_source.text,n).raw_type;for(const x of items)ck("accepted Foundation interface "+n+": "+x,t.includes(x));
 }
 const declaration=n=>ds.find(x=>x.name===n),image=declaration("image_seventeen_fourteen_zero_impossible"),actual=declaration("actual_seventeen_fourteen_zero_impossible"),growth=declaration("growing_eight_thirteen_five_profile");
 ck("generic image lemma only admissible width premise",image.raw_type.includes("(hp : Admissible L p) (hL : 3 ≤ L)")&&!image.raw_type.includes("Canonical"));
 const frames=[
  [image.body,["ng_zero_zero (p 0) 17","p 0 = 8 ∧ carry p 1 = 0 ∧ carry p (L-1) = 1",f.after,"p 1 = 17 ∧ carry p 2 = 1 ∧ carry p (L-2) = 0","rcases hn1 with ⟨hx,ha,hb,hl,hh,he⟩","ng_cell p L 2 1 0 0","growing_head p L 17 hp hg h0","have hl : carry p 1 = p 0 / 10 := rfl"],"generic image obstruction"],
  [actual.body,["previous_columns k W d hk hc","NormalizationBridge.canonical_admissible (orbit 196 (k-1)) r L hr","nextWidth (columnSum r L) L ≤ L+1","image_seventeen_fourteen_zero_impossible (columnSum r L) L hp (by omega)","((hcols 0 (by omega)).trans h0)","((hcols 1 (by omega)).trans h1)","((hcols 2 (by omega)).trans h2)"],"actual SAME image obstruction"],
  [growth.body,["have hp0' : p 0 = 17","simp only [Nat.reduceAdd] at ht1 ht2","have hl2 : carry p 2 = (p 1+1)/10","(17+carry p (L-1))%10 = 7+carry p (L-1)","rw [h1,hres1] at he1","p 1 = 5+9*carry p (L-1)","carry p 2 = carry p (L-1)","rw [h2,hfirst.1,hfirst.2] at he2","have hl3 : carry p 3 = (p 2+carry p (L-1))/10","p 2 = 9*carry p (L-2)","carry p 3 = carry p (L-2)","carry p (L-2) ≤ carry p (L-1)","carry p (L-2) ≤ carry p (L-3)","rcases hbit1 with hu | hu <;> rcases hbit2 with hv | hv","have hs12 : p 1 = p 2"],"growing classification"],
  [pub[0].body,["DecimalWidthGrowth.numeric196_width_bounds k","have hVW : V = W","have hW3 : 3 ≤ W","by_cases hw3 : W = 3","by_cases hw4 : W = 4","have hk3 : 3 ≤ k","previous_columns\n      k W d hk hcanon","(orbit 196 (k-1)) r L hcanR","have hwidthP : nextWidth p L = W := hwidth","have hL : 4 ≤ L","by_cases hng : carry p L = 0","p 0 = 4 ∧ carry p 1 = 0 ∧ carry p (L-1) = 0","p 1 = 6 ∧ carry p 2 = 0 ∧ carry p (L-2) = 1","p 2 = 12 ∧ carry p 3 = 1 ∧ carry p (L-3) = 1","have hcut : L-3 = 2","rw [hcut,hn1.2.1] at hh","Or.inl ?_","growing_eight_thirteen_five_profile p L hp hL hg he0 he1 he2","have hdiag : carry p (L-2) = carry p (L-1)","have hu : carry p (L-1) = 1","have hv : carry p (L-2) = 0","actual_seventeen_fourteen_zero_impossible (k-1) L r\n          (by omega) hcanR (by omega) hp0 hp1' hp2'","have hl3' : carry p 3 = carry p (L-1) := hl3.trans hdiag","have hle : carry p (L-1) ≤ carry p (L-3)","have heven := hp.2.2.2.2 2","rw [hp2'] at heven","rw [hcut,hl2,hbzero]","rw [hcut,hl3']","Or.inr ?_","hp0,hp1,hp2',rfl,hl1,hl2,hl3',rfl,hdiag,rfl,hle,hfive,hsix"],"public implementation"]
 ];
 for(const [body,items,label] of frames)for(const text of items)ck(label+": "+text,body.includes(text));
 ck("emitted fourteen uses explicit NgCell arithmetic",!image.body.includes("ng_zero_one_up_to_eight"));
 ck("actual image helper retains positive clock and width four",actual.raw_type.includes("(hk : 0 < k)")&&actual.raw_type.includes("(hW : 4 ≤ W)"));
 const raw=pub[0].raw_type,begin=raw.indexOf("((L = W ∧"),split=raw.indexOf("       (L+1 = W ∧"),common=raw.slice(0,begin),ng=raw.slice(begin,split),gr=raw.slice(split);
 ck("both literal public branches",begin>=0&&split>begin&&ng.includes(") ∨"));
 const commonFields=["6 ≤ W","5 ≤ k","5 ≤ L","Canonical (orbit 196 (k-1)) r L","Admissible L (columnSum r L)","nextWidth (columnSum r L) L = W","∀ i, i < W →\n        nextColumns (columnSum r L) L i = columnSum d W i"];
 const ngFields=["L = W","6 ≤ L","carry (columnSum r L) L = 0","columnSum r L 0 = 4","columnSum r L 1 = 6","columnSum r L 2 = 12","carry (columnSum r L) 0 = 0","carry (columnSum r L) 1 = 0","carry (columnSum r L) 2 = 0","carry (columnSum r L) 3 = 1","carry (columnSum r L) (L-1) = 0","carry (columnSum r L) (L-2) = 1","carry (columnSum r L) (L-3) = 1"];
 const gFields=["L+1 = W","carry (columnSum r L) L = 1","b ≤ 1","t ≤ 1","columnSum r L 0 = 17","columnSum r L 1 = 5+9*b","columnSum r L 2 = 9*b","carry (columnSum r L) 0 = 0","carry (columnSum r L) 1 = 1","carry (columnSum r L) 2 = b","carry (columnSum r L) 3 = b","carry (columnSum r L) (L-1) = b","carry (columnSum r L) (L-2) = b","carry (columnSum r L) (L-3) = t","b ≤ t","(L = 5 → b = 0 ∧ t = 0)","(L = 6 → t = b)"];
 for(const [region,items,label] of [[common,commonFields,"shared"],[ng,ngFields,"nongrowing"],[gr,gFields,"growing"]])for(const f of items)ck("complete "+label+" return field "+f,region.includes(f));
 ck("SAME row and width witnesses",common.includes("∃ (r : Nat → Nat) (L : Nat)"));
 ck("exact growing bit witnesses",gr.includes("∃ b t : Nat"));
 ck("all-times caller contract has no added clock/width guard",!L.binderInfo(raw).parameter_text.includes("(hk :")&&!L.binderInfo(raw).parameter_text.includes("(hW :"));
 ck("native failure not invented",JSON.parse(E.current_preventive_record.text).native_failure_of_this_source_observed===false);
 ck("review operations remain zero",Object.values(E.operations).every(x=>x===0));
 return {schema:"p196-eight-thirteen-five-independent-source-checks-v1",status:checks.every(x=>x.pass)?"SOURCE_STATIC_PASS_NATIVE_PENDING":"BLOCKED",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,module:mod,endpoints:[ep],public_field_inventory:{shared:commonFields,nongrowing:ngFields,growing:gFields},native_acceptance:false,scalar_enumeration_runs:0};
}
