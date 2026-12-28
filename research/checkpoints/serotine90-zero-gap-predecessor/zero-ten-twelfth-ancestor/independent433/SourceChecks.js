
function reviewActualTwelfth(input,U){
 const observations=[],need=(v,m)=>{if(!v)throw Error(m);},c=s=>s.replace(/\s+/g,""),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const body=r=>input.pool[input.roles[r]].body,J=r=>JSON.parse(body(r));
 const S=body("source"),A=body("audit"),P=body("parent_source"),C=J("construction"),fullName=C.namespace+"."+C.theorem;
 const obs=(id,f)=>{try{observations.push({id,status:"PASS",details:f()});}catch(e){observations.push({id,status:"FAIL",error:String(e.message||e)});}};
 obs("complete-selected-author-and-late-dependency-custody",()=>{
  need(input.whole_bodies===Object.keys(input.pool).length,"Whole body count");
  for(const [sha,e]of Object.entries(input.pool)){const r=U.rawIdentity(U.utf8Encode(e.body,33554432));U.assertIdentity(r,e.record,sha);need(sha===r.computed_git_blob,"Pool identity "+sha);}
  for(const f of J("author_index").files){const e=input.pool[f.record.computed_git_blob];need(e,"Whole author file "+f.path);U.assertIdentity(e.record,f.record,f.path);}
  const first=J("first_complete");
  need(first.source_body===S&&first.audit_body===A&&C.source_body===S&&C.audit_body===A,"First and complete construction preserve selected pair");
  need(input.roles.parent_peer_index==="505eeaaa27ef2525f6c96d2d334fe9ea1fe7dedf","Exact closed parent index");
  need(input.roles.core_peer_index==="412af806b341c72ea97ee2eadbbb3ef8432c56fa","Exact late core index");
  need(J("author_input").core_peer==="437 in progress","Frozen pending annotation preserved");
  return{whole_bodies:input.whole_bodies,selected_files:2,late_core_join:"external",ancestor_replay:0};
 });
 obs("original-eight-whole-parent-and-complete-eight-seventeen-audits",()=>{
  const head="(t ell W : Nat) (d e g : Nat → Nat) (hCommon : CommonFrame t ell d) (hK3 : K3NotNine t ell W d e g)";
  const st=S.indexOf("theorem "+C.theorem+"\n"),resultAt=S.indexOf(C.full_result,st);
  need(st>=0&&resultAt>st,"Exact selected public declaration");
  need(c(S.slice(st,resultAt))===c("theorem "+C.theorem+" "+head+" :"),"No additional original caller input");
  const pn="global_not_nine_three_nongrowing_zero_ten_eleventh_ancestor",ps=P.indexOf("theorem "+pn+"\n"),pr=P.indexOf(C.parent_result,ps);
  need(ps>=0&&pr>ps&&c(P.slice(ps,pr))===c("theorem "+pn+" "+head+" :"),"Exact original parent caller frame");
  need(P.includes(C.parent_result+" := by"),"Whole retained parent result is literal");
  const prefix="("+C.parent_result+") ∧";
  need(C.full_result.startsWith(prefix),"Entire parent is the first conjunct");
  const returned="∀ (p : Nat→Nat) (L : Nat), EarlierHistory t W g p L → columnSum g W 0=11 → carry (columnSum p L) L=0 → carry (T (columnSum p L) L) L=0 → carry (R (columnSum p L) L) L=0 → columnSum g W 1=0 → columnSum g W 2=10 →";
  need(c(C.full_result.slice(prefix.length))===c(returned+C.selected_result),"Exact returned nine conditions and full consequent");
  need(c(C.selected_result)===c(C.selected_parent+" ∧ "+C.new_predecessor),"Whole SAME selected parent extended without deletion");
  const starts=Array.from(A.matchAll(/^example\b/gm),m=>m.index);
  need(starts.length===2,"Two complete imported audit applications");
  const end=A.indexOf("#print axioms",starts[1]);
  const a0=A.slice(starts[0],starts[1]).trim(),a1=A.slice(starts[1],end).trim();
  const args=C.original_arguments.join(" "),retArgs=C.returned_arguments.join(" ");
  const retBinders="(p : Nat→Nat) (L : Nat) (hHistory : EarlierHistory t W g p L) (hEleven : columnSum g W 0=11) (hcU : carry (columnSum p L) L=0) (hcT : carry (T (columnSum p L) L) L=0) (hcR : carry (R (columnSum p L) L) L=0) (hZero : columnSum g W 1=0) (hGTen : columnSum g W 2=10)";
  need(c(a0)===c("example "+head+" : "+C.full_result+" := by exact "+fullName+" "+args),"Full8 exact audit type and application");
  need(c(a1)===c("example "+head+" "+retBinders+" : "+C.selected_result+" := by exact ("+fullName+" "+args+").2 "+retArgs),"Full17 exact audit type and application");
  need(A.includes("#print axioms "+fullName),"Complete imported axiom query");
  return{original_arguments:8,applied_arguments:17,whole_parent_retained:true,additional_caller_guard_or_width:0};
 });
 obs("same124-witness-retention-and-eight-new-fields",()=>{
  const proof=C.new_proof,unpack=/obtain ⟨([\s\S]*?)⟩ :=\s*hParent\.2/.exec(proof);
  need(unpack,"Whole parent unpack");
  const names=unpack[1].split(",").map(x=>x.trim());
  need(eq(names,C.retained_names)&&names.length===124,"Exact SAME124 retained names");
  const rebuilt=/refine ⟨(a,N,ha,[\s\S]*?)⟩/.exec(proof);
  need(rebuilt,"Whole extended witness reconstruction");
  const rebuiltNames=rebuilt[1].split(",").map(x=>x.trim()),added=["twelfthDigit","Z","hTwelfthCanon","hZ28","hTwelfthAdm","hTwelfthLower","hTwelfthUpper","?_"];
  need(eq(rebuiltNames,[...C.retained_names,...added])&&rebuiltNames.length===132,"SAME124 plus exactly8 fields");
  need(c(proof).includes(c("hParent.2 p L hHistory hEleven hcU hcT hcR hZero hGTen")),"Exact nine returned parent operands");
  need(c(proof).includes(c("refine ⟨hParent,?_⟩")),"Whole unmodified parent first");
  need(S.includes(C.full_result+" := "+proof),"Full public proof is the saved construction");
  need(!/\b(?:omega|native_decide|sorry|admit)\b/.test(proof),"No public solver or proof hole");
  return{retained_names:124,result_names:132,new_profile_conditions:["columnSum p L j=7","L=2*j+3"],public_solver_calls:0};
 });
 obs("three-small-helpers-actual-clock-width-and-full12-call",()=>{
  need(S.includes(C.helpers),"All three complete helper declarations");
  for(const part of [
   "private theorem twelfth_clock (t : Nat) (ht : 110≤t) : 2≤t-11 ∧ (t-11)-1=t-12",
   "private theorem twelfth_width (t Z : Nat) (ht : 110≤t) (hLower : (t-12)+11≤4*Z) : 28≤Z",
   "private theorem same_even_center (Z V j : Nat) (hWidth : V=Z+1) (hMiddle : V=2*j+1) (hj : 4≤j)"
  ])need(c(C.helpers).includes(c(part)),"Literal small helper inlet");
  const F=body("foundation");
  need(c(F).includes(c("theorem numeric196_width_bounds (K : Nat) : ∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧ K+11 ≤ 4*W ∧ 2*W ≤ K+7")),"Exact existing numeric-width provider type");
  for(const part of [
   "DecimalWidthGrowth.numeric196_width_bounds (t-12)",
   "twelfth_width t Z hCommon.1 hTwelfthLower",
   "NormalizationBridge.canonical_admissible (orbit 196 (t-12)) twelfthDigit Z hTwelfthCanon",
   "have hTwelfthPrevious : Canonical (orbit 196 ((t-11)-1)) twelfthDigit Z := by rw [hClock.2] exact hTwelfthCanon",
   "P196.Direct196Nongrowth.EPrefixForcedGrowing.e_prefix_forces_growing_predecessor 196 (t-11) (by decide : 0<196) hClock.1 twelfthDigit earlierDigit Z V hTwelfthPrevious hEarlierCanon (Nat.le_trans (by decide : 5≤28) hV28) ⟨hE0,hE1,hE2,hE3,hE4⟩"
  ])need(c(C.new_proof).includes(c(part)),"Exact clock/width/core operand");
  need((C.new_proof.match(/EPrefixForcedGrowing\.e_prefix_forces_growing_predecessor/g)||[]).length===1,"Exactly one new full12 core call");
  return{new_helper_Nat_arities:[1,2,3],actual_predecessor_clock:"t-12",derived_width:"28<=Z",core_operands:12,new_core_calls:1};
 });
 obs("complete-core-cases-free-bit-and-same-center-identities",()=>{
  const core=body("core_source"),start=core.indexOf("theorem e_prefix_forces_growing_predecessor"),cut=core.indexOf(" := by",start);
  need(start>=0&&cut>start,"Complete core public header");
  const h=core.slice(start,cut),colon=h.indexOf(" :\n");
  need(colon>=0,"Core result delimiter");
  const coreResult=h.slice(colon+2).trim(),renamed=coreResult.replace(/\b(f|e|M|L)\b/g,w=>({f:"twelfthDigit",e:"earlierDigit",M:"Z",L:"V"}[w]));
  need(c(renamed)===c(C.core_result),"Entire imported result renamed literally");
  need(c(C.new_profile).includes(c("("+C.core_result+") ∧ Z=2*j")),"Whole core result precedes center addition");
  need(c(C.core_result).includes(c("backCarry (columnSum twelfthDigit Z) Z 5 ≤ 1")),"Common high-tail reflected bit remains bounded");
  for(const part of [
   "same_even_center Z V j hCore.2.2.1 hVForm hj4",
   "have hs := hTwelfthAdm.2.2.2.1 (j-1) hjPrevZ",
   "rw [hjPrevMirror] at hs",
   "change carry (columnSum twelfthDigit Z) (Z-j)= carry (columnSum twelfthDigit Z) j",
   "change carry (columnSum twelfthDigit Z) (Z-(j-1))= carry (columnSum twelfthDigit Z) (j+1)",
   "change carry (columnSum twelfthDigit Z) (Z-(j+1))= carry (columnSum twelfthDigit Z) (j-1)",
   "exact ⟨hCore,hZForm,hMiddlePair,hBackCenter,hBackPrevious,hBackNext⟩"
  ])need(c(C.new_proof).includes(c(part)),"Exact central projection/identity");
  need(c(body("foundation")).includes(c("def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)")),"Exact backCarry definition");
  return{first_column_phases:2,fifth_column_phases:4,necessary_factored_cases:8,unconditional_high_tail_value_not_added:true,center_width:"Z=2*j",center_pair_equal:true,reflected_identities:3};
 });
 obs("whole-creation-inverse-history-and-source-only-scope",()=>{
  const inv=J("creation_inverse"),ar=J("author_review"),manual=J("manual");
  need(eq(inv.counts,{pairs:2,stages:2,positions:2,whole_bodies:3}),"Complete creation counts");
  let stages=0;
  for(const p of inv.pairs){
   let s=p.before;
   for(const e of p.stages){need(s.slice(e.offset,e.offset+e.deleted.length)===e.deleted,"Recorded creation deletion");s=s.slice(0,e.offset)+e.inserted+s.slice(e.offset+e.deleted.length);stages++;}
   need(s===p.after,"Whole creation result");
   need(p.after===body(p.name),"Selected source/audit construction");
   for(const e of [...p.stages].reverse()){need(s.slice(e.offset,e.offset+e.inserted.length)===e.inserted,"Recorded reverse span");s=s.slice(0,e.offset)+e.deleted+s.slice(e.offset+e.inserted.length);}
   need(s===p.before&&p.before==="","Exact reverse to absent file");
   U.assertIdentity(U.rawIdentity(U.utf8Encode(p.after,33554432)),p.after_record,p.name);
  }
  need(stages===2&&inv.source_corrections===0,"Creation only, no hidden selected repair");
  need(ar.author_comparison_invocations===0&&ar.native_calls===0&&ar.inverse_evaluation===0&&ar.rank_recomputation===0,"Author manual-only execution boundary");
  need(manual.private_helpers.length===3&&manual.topics.length===12,"Complete manual coverage");
  need(input.contribution_disclosure&&input.preparation_history.length>0,"Contribution and preparation history retained");
  return{creation:"2/2/2/3",manual_topics:12,source_corrections:0,author_or_ancestor_replay:0,native_admission_claim:false};
 });
 const passed=observations.filter(x=>x.status==="PASS").length;
 return{schema:"P196_ACTUAL_TWELFTH_PREDECESSOR_INDEPENDENT433_RESULT_V1",status:passed===observations.length?"PASS_SOURCE_API_OBSERVATIONS_ONLY":"FAIL_RETAINED",summary:{total:observations.length,passed,failed:observations.length-passed},observations,invocation:1,operations:{lean:0,native:0,inverse_algorithm:0,rank:0,author_or_ancestor_checker_replay:0},qualification:"Independent actual integration source/API review only. No compilation, actual first-hit existence, branch closure or global196 conclusion."};
}
