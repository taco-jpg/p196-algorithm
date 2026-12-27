return function buildMatchedFollowing(I) {
 const {H,U}=new Function(I.utils+"return {H,U};")();
 const records=[],ck=(name,passed,evidence=null)=>{records.push({name,passed:!!passed,evidence});if(!passed)throw Error(name);};
 for(const[k,v]of Object.entries(I.dependencies)){const p=H.textPin(v.raw);ck("Whole dependency "+k,p.bytes===v.pin.bytes&&p.sha256===v.pin.sha256&&p.git_blob===v.pin.git_blob,p);}
 const M="P196.Direct196Nongrowth.GroupThreeCutEightMatchedFollowing";
 const helpers=["ng_emission","low_bounds","back_bounds","ng_relation","low_bit","back_bit","growth_identity"];
 const copied=helpers.map(n=>U.decl(I.dependencies.helper_source.raw,n));
 const settings="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n";
 const source="import P196.Foundations.LychrelDigitSums\nimport P196.Direct196Nongrowth.GroupThreeCutEightFourFollowing\n\n"+
  "/-! SOURCE_ONLY_UNCOMPILED. The next SAME M-to-K transition is joined to the retained K/J/C/B frame. The matched K=4 alternative is impossible; the K=5 alternative has tighter B/F ranges and a conditional F=18 phase restriction. No complete cut8 exclusion or actual occurrence is asserted. -/\n"+
  settings+"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nnamespace "+M+"\n\n"+
  copied.join("\n")+"\n"+I.fragments.four+"\n"+I.fragments.five_helpers+"\n"+I.fragments.five_public+"\nend "+M+"\n";
 const names=["matched_fourth_following_impossible","matched_fifth_following_tightens_bounds"],arities=[29,28],endpoints=[],examples=[];
 for(let i=0;i<names.length;i++){
  const n=names[i],sig=U.signature(source,n),type=sig.binderText+" :\n    "+sig.returnType.trim(),fq=M+"."+n;
  ck("Exact complete public arity "+n,sig.names.length===arities[i],sig.names);
  ck("Actual M/K width relation "+n,sig.binderText.includes("(hm : Admissible N m)")&&sig.binderText.includes("(hk : Admissible (N+1) k)"));
  ck("Next actual column room "+n,sig.binderText.includes("(hRoom : i+1<N)"));
  ck("The same M next map is explicit "+n,sig.binderText.includes("(hMKNext : nextColumns m N (i+1)=k (i+1))"));
  ck("All same K/J/C maps retained "+n,["hKJ : ∀ r","hJC : ∀ r","hCB : ∀ r"].every(x=>sig.binderText.includes(x)));
  ck("Matched carry is actual rather than a free bit "+n,sig.binderText.includes("(hMatched : m i=k i+9*backCarry m N i)"));
  ck("No named profile table in full audit "+n,!/Profile|forkSources|retainedTriples|DoubleLowGuard/.test(type));
  examples.push("example "+type+" :=\n  @"+fq+" "+sig.names.join(" ")+"\n\n#check @"+fq+"\n#print axioms "+fq+"\n");
  endpoints.push({name:n,fully_qualified_name:fq,argument_count:arities[i],arguments:sig.names,complete_type:type,expanded_audit_type:type});
 }
 const audit="import "+M+"\n\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n"+examples.join("\n");
 const metadata={schema:"p196-cut-eight-matched-following-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:M,
  source_path:"GroupThreeCutEightMatchedFollowing.lean.txt",audit_path:"ImportedAudit.lean.txt",
  imports:["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.GroupThreeCutEightFourFollowing"],
  source:H.textPin(source),audit:H.textPin(audit),endpoints};
 for(let i=0;i<helpers.length;i++)ck("Literal existing helper "+helpers[i],U.decl(source,helpers[i])===copied[i],H.textPin(copied[i]));
 const point=U.signature(I.dependencies.point_source.raw,"physical_fourth_following_unique_ports");
 ck("Current exact 24-input point",point.names.length===24);
 ck("Unique point returns the required bits",["carry k (i+1)=0","carry j (i+1)=1","carry c (i+1)=0","carry b (i+1)=0",
  "backCarry k L (i+1)=1","backCarry j L (i+1)=1","backCarry c L (i+1)=0","backCarry b L (i+1)=1"].every(x=>point.returnType.includes(x)));
 for(const token of ["have hBLower : 9≤b i","have hCLower : 4≤c i","have hJEleven : 11≤j i",
  "have hLower := physical_following_high_frame_lower_fifteen","have hUpper := matched_four_growth_next_upper_fourteen"])
  ck("Fourth-branch analytic join "+token,I.fragments.four.includes(token));
 for(const token of ["k i=0 := by","17≤k i := by","k (i+1)+backCarry m N i≤15",
  "have hPrev : (i+1)-1=i","rw [hPrev] at he"])
  ck("Private following-frame fact "+token,I.fragments.five_helpers.includes(token));
 for(const token of ["have hNotNine : b i≠9","have hTwoBit : b i=2 → backCarry b (N+1) (i+1)=1",
  "have hFLower : 6≤f i","have hEighteen : f i=18 →","m i=5 ∧ backCarry m N i=0 ∧ k (i+1)=15"])
  ck("Fifth-branch analytic refinement "+token,I.fragments.five_public.includes(token));
 ck("All three further joins use the actual next maps",U.count(I.fragments.five_public,"hKJ (i+1) (by omega)")===3&&U.count(I.fragments.five_public,"hJC (i+1) (by omega)")===3);
 ck("Conditional F18 retains the actual M carry",U.signature(source,names[1]).returnType.includes("(f i=18 → m i=5 ∧ backCarry m N i=0 ∧ k (i+1)=15)"));
 ck("Ten residual F values remain conclusion-side",U.signature(source,names[1]).returnType.includes("(f i≠10 ∧ f i≠12 ∧ f i≠13 →"));
 ck("No selected stop or palindrome caller is invented",!endpoints.some(e=>e.arguments.includes("hPal")||e.arguments.includes("hSelected")));
 ck("No proof placeholder, native oracle or old producer",!/\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(source)&&!source.includes("retained_states"));
 ck("Both growth bounds normalize the predecessor index",U.count(source,"have hPrev : (i+1)-1=i := by omega")===2);
 const peer=JSON.parse(I.dependencies.point_peer.raw);
 ck("Complete667 source review is bound without rerun",peer.checks===667&&peer.findings===20&&JSON.stringify(peer.candidate).includes(I.dependencies.point_source.pin.git_blob));
 const findings=[
  "The same growing M-to-K map is used at the next index; no new actual row witness is selected.",
  "The retained K=4 point fixes the next K/J/C/B low and reflected carry frame.",
  "That next four-row frame forces Knext at least15.",
  "The matched M coefficient with base4 gives Knext at most14, closing the K=4 alternative.",
  "The argument requires room for the next actual M column, stated exactly as i+1<N.",
  "For K=5 the matched M equation bounds Knext between4 and15 and retains Knext+backMcurrent at most15.",
  "The current K/J/C maps initially give B between2 and9.",
  "B=9 forces three next reflected bits to1 and hence Knext at least17, contradicting the actual M upper bound.",
  "B=2 with next B reflected bit0 forces all four next reflected bits0 and hence Knext=0.",
  "The actual M lower bound excludes that frame, so B=2 requires next reflected bit1.",
  "Consequently B is2..8, its next low carry is0, and F=2B+1+backBnext is6..18.",
  "F=18 fixes the next high frame and Knext=15; the retained M carry must be0 and the current M coefficient5.",
  "Thus F=18 excludes the current M=14 branch, while both original M8 phases remain possible in other cases.",
  "The prior exclusions10,12,13 are consumed only in a conclusion-side implication listing the ten remaining F values.",
  "The source is uniform analytic Lean; no finite projection, old graph, solver or producer is executed as a proof.",
  "Every imported example applies all public arguments, with all actual maps and carry assumptions explicit.",
  "The f88 and60c995 packets remain immutable; the667 source review is reused without replay, and native verification remains pending."
 ];
 const provenance={schema:"p196-cut-eight-matched-following-provenance-v1",
  dependencies:Object.fromEntries(Object.entries(I.dependencies).map(([k,v])=>[k,v.pin])),
  helpers:helpers.map((name,i)=>({name,source:I.dependencies.helper_source.pin,fragment:H.textPin(copied[i])})),
  point_used:{source:I.dependencies.point_source.pin,name:"physical_fourth_following_unique_ports",arity:24,fragment:H.textPin(U.decl(I.dependencies.point_source.raw,"physical_fourth_following_unique_ports"))},
  reused_independent:{manifest:I.dependencies.point_peer.pin,checks:667,findings:20,replayed:false},
  actual_use_note:"At the SAME cut8 continuation i=9, the existing midpoint bound gives room10<N. The former M matching equation and carry equality supply hMatched. Root owns the full24 actual attachment.",
  finite_projection_note:"Earlier necessary local rows did not impose this additional SAME M next-column compatibility; such rows do not certify full-word realizations.",
  actions:{host:false,native:false,old_solver:false,old_graph:false,ref:false}};
 const report={schema:"p196-cut-eight-matched-following-author-v1",status:"PASS_AUTHOR_SOURCE_DATA_ONLY_UNCOMPILED",
  checks:records.length,findings:findings.length,records,finding_records:findings,module:M,source:H.textPin(source),audit:H.textPin(audit),arities,
  actions:provenance.actions};
 return {source,audit,metadata,provenance,report};
};
