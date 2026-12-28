function reviewZeroSixteenFifth436(input,U) {
  const checks=[];
  const identity=s=>U.rawIdentity(U.utf8Encode(s,33554432));
  const same=(a,b)=>!!a&&!!b&&a.bytes===b.bytes&&(a.computed_git_blob||a.git_blob)===(b.computed_git_blob||b.git_blob)&&a.sha256===b.sha256;
  const check=(name,fn)=>{try{checks.push({name,status:fn()===true?"PASS":"FAIL"});}catch(e){checks.push({name,status:"ERROR",error:String(e&&e.message||e)});}};
  const A=JSON.parse(input.author_input.body),pool=A.pool,R=A.roles,get=r=>pool[R[r]].body;
  const source=get("source"),audit=get("audit"),parent=get("parent_source");
  const C=JSON.parse(get("working_construction")),M=JSON.parse(get("operand_map")),H=JSON.parse(get("history")),I=JSON.parse(get("inverse"));
  const author=JSON.parse(input.supplements.author_review.body),authorChecks=JSON.parse(input.supplements.author_checks.body);
  const parentPeer=JSON.parse(get("parent_peer_review")),donorPeer=JSON.parse(get("donor_peer_review"));
  const rayAdmission=JSON.parse(get("ray_admission")),offsetAdmission=JSON.parse(get("offset_admission"));
  const endpoint="global_not_nine_three_nongrowing_zero_sixteen_fifth_profile";
  const originalHeader="(t ell W : Nat) (d e g : Nat → Nat)\n    (hCommon : CommonFrame t ell d)\n    (hK3 : K3NotNine t ell W d e g)";
  const has=(s,parts)=>parts.every(x=>s.includes(x));
  const lists=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
  function publicParts(s,name){
    const mark="theorem "+name+"\n",at=s.indexOf(mark),hs=at+mark.length;
    const he=s.indexOf(" :\n",hs),ps=s.indexOf(" := by",he),ns=s.indexOf("\nend ",ps),ax=s.indexOf("\n#print axioms ",ps);
    const end=ax>=0&&ax<ns?ax:ns;
    if(at<0||he<hs||ps<he||end<ps)throw Error("Public declaration boundary unavailable");
    return {header:s.slice(hs,he).trim(),result:s.slice(he+3,ps).trim(),proof:s.slice(ps+6,end).trim()};
  }
  const pub=publicParts(source,endpoint),old=publicParts(parent,"global_not_nine_three_nongrowing_zero_sixteen_continuation");
  const starts=[...audit.matchAll(/^example\b/gm)].map(x=>x.index);
  function auditParts(n){
    const end=n+1<starts.length?starts[n+1]:audit.indexOf("#print axioms",starts[n]);
    const s=audit.slice(starts[n],end),hs="example".length,he=s.indexOf(" :\n",hs),ps=s.indexOf(" := by",he);
    if(he<0||ps<0)throw Error("Audit declaration boundary unavailable");
    return {header:s.slice(hs,he).trim(),result:s.slice(he+3,ps).trim(),proof:s.slice(ps+6).trim()};
  }
  const audits=[auditParts(0),auditParts(1),auditParts(2)];
  const actualAt=source.indexOf("private theorem actual_fifth_profile\n");
  const actualEnd=source.indexOf("\ntheorem "+endpoint,actualAt);
  const actual=source.slice(actualAt,actualEnd),actualProof=actual.slice(actual.indexOf(" := by")+6).trim();
  const dataStart=actual.indexOf("(hData :\n")+"(hData :\n".length,dataEnd=actual.indexOf(") :\n",dataStart);
  const parentSelected=A.whole_parent_type.slice(A.whole_parent_type.lastIndexOf("\n    let u :=")+1).trim();
  const scalarNames=["fifth_cancel","fifth_lower","fifth_seven","fifth_eight","fifth_values","fifth_after_sixteen","fifth_after_seventeen","fifth_after_eighteen","fifth_after_nine","fifth_positive_tail","fifth_growing_phases","fifth_G_exclusions","fifth_G_bounds","fifth_E_values"];
  const copyNames=["growing_balance","reflected_eq","nongrowing_eq","scalar_window","low_window","reflected_window","scalar_ray_pair","scalar_bit_cases","scalar_nonzero_bit","scalar_third_first_window"];
  const transports=["incoming_fifth_phases","incoming_seven_reflected_one","fifth_raw_rows","fifth_filter_rows","actual_fifth_profile"];
  const forwardApply=(s,edit)=>{
    const b=U.utf8Encode(s,33554432),d=U.utf8Encode(edit.delete,33554432),ins=U.utf8Encode(edit.insert,33554432),at=edit.at_utf8;
    if(!Number.isSafeInteger(at)||at<0||at+d.length>b.length||!U.equalBytes(b.slice(at,at+d.length),d))throw Error("Invalid exact UTF-8 span");
    const out=new Uint8Array(b.length-d.length+ins.length);out.set(b.slice(0,at));out.set(ins,at);out.set(b.slice(at+d.length),at+ins.length);
    return U.utf8Decode(out,33554432);
  };
  check("Whole frozen35-body author input",()=>same(identity(input.author_input.body),input.author_input.record)&&input.author_input.record.computed_git_blob==="adcd03e3a0507573af08bd7acb7eea1009856124");
  check("Every inherited complete body authenticates",()=>Object.keys(pool).length===35&&Object.entries(pool).every(([git,w])=>same(identity(w.body),w.record)&&(w.record.computed_git_blob||w.record.git_blob)===git));
  check("Four complete author receipt supplements authenticate",()=>Object.keys(input.supplements).length===4&&Object.values(input.supplements).every(w=>same(identity(w.body),w.record)));
  check("Selected source and audit pins",()=>same(identity(source),input.selected.source)&&same(identity(audit),input.selected.audit)&&R.source==="318277c2b0df41794595c650d2081c611630a982"&&R.audit==="de51762d0b2bb7862e322dd9a05699f00d35318b");
  check("Author46 first outcome is preserved without replay",()=>author.comparison.invocations===1&&author.comparison.total===46&&author.comparison.passed===46&&author.comparison.failed.length===0&&authorChecks.status==="PASS"&&authorChecks.total===46&&authorChecks.passed===46);
  check("Closed parent and donor exact bindings",()=>parentPeer.selected.source.computed_git_blob===R.parent_source&&donorPeer.selected.source.computed_git_blob===R.donor_source&&R.parent_peer_index==="a90f0201722087cadddf35f843e51a67371e2fd5"&&R.donor_peer_index==="07d5fdf553df2c2cf957b72a098ffdf9c7e890bd");
  check("Exact source imports",()=>lists([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroSixteenContinuation","P196.Direct196Nongrowth.GrowingMatchedNineZeroRay"]));
  check("Original8 header is literal in source and parent",()=>pub.header===originalHeader&&old.header===originalHeader&&A.original_header===originalHeader&&M.original_header===originalHeader);
  check("Whole parent type is the literal first conjunct",()=>old.result===A.whole_parent_type.trim()&&M.whole_parent_type===A.whole_parent_type&&pub.result===A.complete_type.trim()&&pub.result.startsWith("(\n"+A.whole_parent_type));
  check("Returned selector preserves original conditions and G2sixteen",()=>A.returned_selectors===M.returned_selector_prefix&&pub.result.includes(A.returned_selectors+A.new_result)&&A.new_result===M.full_result);
  check("Public proof reuses the whole parent exactly once",()=>has(pub.proof,["have hParent := global_not_nine_three_nongrowing_zero_sixteen_continuation\n    t ell W d e g hCommon hK3","refine ⟨hParent,?_⟩","intro p L hHistory hEleven hcU hcT hcR hGZero hGSixteen","(hParent.2 p L hHistory hEleven hcU hcT hcR hGZero hGSixteen)"])&&(pub.proof.match(/have hParent :=/g)||[]).length===1);
  check("Private transport consumes the full exact parent selected type",()=>dataEnd>dataStart&&actual.slice(dataStart,dataEnd).trim()===parentSelected&&actualProof===C.selected_actual_proof.trim());
  check("SAME incoming witness and matched states are returned",()=>has(actualProof,["⟨a,N,ha,hWidth,hGrow,hActualMap,hA2,hLA3,hA3,hLA4,hA4,hLA5,","exact ⟨a,N,ha,hWidth,hGrow,hActualMap,hA2,hLA3,hA3,hLA4,hA4,hLA5,"])&&A.new_result.includes("Canonical (orbit 196 (t-7)) a N ∧ N+1=L ∧ carry A N=1"));
  check("All required room is inherited from EarlierHistory",()=>get("original_history").includes("Canonical (orbit 196 (t - 6)) p L ∧ 29 ≤ L ∧")&&actualProof.includes("have hN : 7≤N := by omega")&&M.no_new_caller_width===true);
  check("All ten copied declarations are byte-identical to their recorded donor",()=>lists(C.copies.map(x=>x.name),copyNames)&&C.copies.every(x=>source.includes(x.body)&&pool[x.donor.computed_git_blob].body.includes(x.body)));
  check("All14 new scalar bodies and independent assessments are complete",()=>lists([...C.new_scalar_helpers.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),scalarNames)&&source.includes(C.new_scalar_helpers)&&lists(input.scalar_assessments.map(x=>x.name),scalarNames)&&Math.max(...input.scalar_assessments.map(x=>x.nat_values))===5);
  check("All five transport and assembly bodies are retained",()=>source.includes(C.transport.phase_after)&&source.includes(C.transport.ray_after)&&source.includes(C.new_logic_assemblies)&&source.includes(C.selected_actual_proof)&&lists(input.transport_assessments.map(x=>x.name),transports)&&[...source.matchAll(/^private theorem /gm)].length===29);
  check("No public solver or selected axiom is introduced",()=>!/\b(?:omega|aesop|decide|native_decide)\b/.test(pub.proof)&&!/\b(?:sorry|admit)\b/.test(source)&&!/^(?:axiom|opaque)\s/m.test(source)&&!/\bomega\b/.test(C.new_logic_assemblies));
  check("Incoming cancellation and lower bound use the same current low bit",()=>has(C.transport.phase_after,["rw [hOutput,hPrevious,hLow] at hRaw","fifth_cancel x (carry A 6) (A 5)","rw [hLow] at hWindow","hH hWindow.1 hBalance"])&&A.new_result.includes("U 5+10*carry A 6=A 5+8+backCarry A N 5"));
  check("Both zero-offset eight phases remain explicit",()=>has(A.new_result,["(A 5=0 ∧ carry A 6=0 ∧ backCarry A N 5=0) ∨","(A 4=17 ∧ A 5=9 ∧ carry A 5=1 ∧ carry A 6=1 ∧\n          backCarry A N 5=1 ∧ backCarry A N 6=1)"]));
  check("The sole positive-offset call uses exact14 operands with offset1",()=>has(C.transport.phase_after,["A N 5 8 1 (backCarry A N 4) hA ⟨by decide,by omega⟩ hGrow","hPrevious hLow rfl (hOutput.trans hNine) ⟨by decide,by decide⟩"])&&(source.match(/\.physical_matched_growing_offset\b/g)||[]).length===1&&get("offset_source").includes("(hOffset : 1≤c ∧ c≤8)"));
  check("Accepted offset identity is bound without replay",()=>offsetAdmission.decision==="ADMIT_EXACT_CONDITIONAL_FULL14"&&same(offsetAdmission.source,pool[R.offset_source].record)&&offsetAdmission.arguments===14);
  check("The seven-phase ray call has all exact14 actual operands",()=>has(C.transport.ray_after,["A U N 6 hA hU (by omega) hGrow hMap hANine hUNine","hLow6 hBack6 hZero","(hMap : ∀ m, m<N+1 → nextColumns A N m=U m)"])&&(source.match(/\.growing_matched_nine_zero_ray_impossible\b/g)||[]).length===1);
  check("Ray source contract and accepted exact source/audit join",()=>{
    const accepted=rayAdmission.accepted_modules["P196.Direct196Nongrowth.GrowingMatchedNineZeroRay"];
    return same(accepted.source,pool[R.ray_source].record)&&same(accepted.audit,pool[R.ray_audit].record)&&accepted.full_explicit_arguments===14&&has(get("ray_source"),["(hMK : ∀ r, r<N+1 → nextColumns m N r=k r)","(hMNine : m i=9) (hKNine : k i=9) (hLow : carry m i=1)","(hMBack : backCarry m N i=0) (hKBack : backCarry k (N+1) i=0) : False"]);
  });
  check("Actual ray map includes the outer column and preserves N/N+1",()=>has(actualProof,["have hUNext : Admissible (N+1) U","have hWholeMap : ∀ m, m<N+1 → nextColumns A N m=U m","incoming_seven_reflected_one A U N hA hUNext hN","hGrow hWholeMap hA5 hLow6 hBack5 hBack6"]));
  check("Physical index5 low/reflected inlets are exact100/011",()=>has(actual,["carry u 5=1 ∧ carry (T u L) 5=0 ∧ carry (R u L) 5=0","backCarry u L 5=0 ∧ backCarry (T u L) L 5=1 ∧ backCarry (R u L) L 5=1"])&&has(actualProof,["rw [hBU5] at hRefU","rw [hBT5] at hRefT","rw [hBR5] at hRefR"]));
  check("All four correlated groups retain free h/k/j",()=>has(A.new_result,["U 5=7 ∧ T U L 5=16 ∧ R U L 5=12+k ∧ G 5=4+2*k+j ∧ h=1","U 5=8 ∧ T U L 5=17 ∧ R U L 5=14+k ∧ G 5=8+2*k+j ∧ h=0 ∧ 1≤k+j","U 5=8 ∧ T U L 5=18 ∧ R U L 5=16+k ∧ G 5=12+2*k+j ∧ h=1 ∧ 1≤k+j","U 5=9 ∧ T U L 5=9 ∧ R U L 5=9 ∧ G 5=9 ∧ h=0 ∧ k=1 ∧ j=1","h≤1 ∧ k≤1 ∧ j≤1"]));
  check("Both parent E branches supply only the shared backG4/backG5 equality",()=>has(actualProof,["have hBackJoin : backCarry G W 4=backCarry G W 5","rcases hEPhases with ⟨_,_,_,hb4,hb5,_,_⟩ | ⟨_,_,_,hb4,hb5,_,_⟩","exact hb4.trans hb5.symm"]));
  check("G/E map, current low and exact balance are preserved",()=>has(actualProof,["hFull.previous.original.entry.incoming_columns m (by omega)","rw [hGE 5 (by omega),hG4,hCG5,hBackJoin] at hRawG","have hLowG6 : carry G 6=(G 5+1)/10"])&&A.new_result.includes("E 5+10*(carry G 6+backCarry G W 5)=G 5+10+backCarry G W 5"));
  check("Complete ThreeProfile type supports both exact exclusions",()=>has(get("profiled"),["def ThreeProfile (L : Nat) (e : Nat → Nat) : Prop :=","columnSum e L i ≠ 3 ∧ columnSum e L i ≠ 8 ∧","columnSum e L i ≠ 13 ∧ columnSum e L i ≠ 18","three : k = 3 → ThreeProfile L e"])&&has(actualProof,["hProfile.three (by rfl) 5 (by omega)","exact ⟨hx.2.2.1,hx.2.2.2.2.2⟩"]));
  check("G8/G12 filtering keeps both G9/E phases",()=>has(A.new_result,["G 5≠8 ∧ G 5≠12","((G 5=9 ∧ ((E 5=9 ∧ backCarry G W 5=0) ∨","(E 5=0 ∧ backCarry G W 5=1)))","carry E 5=0"])&&actualProof.includes("hGPhases hEExcluded.1 hEExcluded.2"));
  check("Full8 imported audit has the exact whole type and ordered call",()=>starts.length===3&&audits[0].header===originalHeader&&audits[0].result===A.complete_type.trim()&&audits[0].proof==="exact "+endpoint+" t ell W d e g hCommon hK3");
  check("Full16 imported audit retains G2sixteen as an implication",()=>audits[1].header===(originalHeader+"\n"+A.audit_extra16).trim()&&audits[1].result===("columnSum g W 2=16 →\n"+A.new_result).trim()&&audits[1].proof==="exact ("+endpoint+" t ell W d e g hCommon hK3).2\n    p L hHistory hEleven hcU hcT hcR hGZero");
  check("Full17 imported audit binds the same ninth selector",()=>audits[2].header===(originalHeader+"\n"+A.audit_extra16+"\n    (hGSixteen : columnSum g W 2=16)").trim()&&audits[2].result===A.new_result.trim()&&audits[2].proof==="exact ("+endpoint+" t ell W d e g hCommon hK3).2\n    p L hHistory hEleven hcU hcT hcR hGZero hGSixteen");
  check("Audit import and public axiom query are exact",()=>lists([...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[A.module])&&lists([...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),["Direct196Nongrowth.K3NotNineThreeNongrowingZeroSixteenFifthProfile."+endpoint]));
  check("Creation inverse has complete2/2/2/3 bodies",()=>I.counts.pairs===2&&I.counts.stages===2&&I.counts.positions===2&&I.counts.complete_bodies===3&&I.pairs.length===2&&Object.keys(I.pool).length===3&&Object.entries(I.pool).every(([git,w])=>same(identity(w.body),w.record)&&w.record.computed_git_blob===git));
  for(const pair of I.pairs){
    check("Complete forward construction: "+pair.role,()=>{
      let s=I.pool[pair.before.computed_git_blob].body;
      if(!same(identity(s),pair.before))return false;
      for(const e of pair.stages)s=forwardApply(s,e);
      return same(identity(s),pair.after)&&s===(pair.role==="source"?source:audit);
    });
    check("Complete reverse construction: "+pair.role,()=>{
      let s=I.pool[pair.after.computed_git_blob].body;
      for(const e of pair.reverse)s=forwardApply(s,e);
      return same(identity(s),pair.before)&&s===I.pool[pair.before.computed_git_blob].body;
    });
  }
  check("Precomplete component correction remains whole and separate",()=>C.transport.precomplete_transport_correction.before.includes("hA.4.4.1")&&C.transport.precomplete_transport_correction.before.includes("A 5=5+9*backCarry A N 5")&&C.transport.precomplete_transport_correction.after===C.transport.phase_after&&H.selected_changes_after_first_complete===0&&H.source_comparisons_before_intent===0);
  check("Construction selected identities and late parent history are exact",()=>same(C.selected_source,identity(source))&&same(C.selected_audit,identity(audit))&&H.parent_peer_late_binding.index.computed_git_blob===R.parent_peer_index&&H.parent_peer_late_binding.review.computed_git_blob===R.parent_peer_review);
  check("Independent manual and scope coverage is complete",()=>input.manual_topics.length===16&&input.scalar_assessments.length===14&&input.transport_assessments.length===5&&input.independence_disclosure.length===3&&input.comparison_state.independent_dispatches_before===0);
  check("No new caller premise or prohibited execution is claimed",()=>M.no_new_caller_guard===true&&M.no_new_caller_width===true&&Object.values(input.restrictions).every(x=>x===0)&&A.native===0&&A.finite_enumeration===0&&A.ancestor_gate_replay===0);
  const passed=checks.filter(x=>x.status==="PASS").length,failed=checks.filter(x=>x.status==="FAIL").length,errors=checks.filter(x=>x.status==="ERROR").length;
  return {schema:"p196-436-zero-sixteen-fifth-independent-source-checks-v1",status:failed===0&&errors===0?"PASS_SOURCE_COMPARISONS_ONLY":"QUALIFIED_SOURCE_COMPARISON_FAILURE",first_invocation:true,total:checks.length,passed,failed,errors,checks,selected:input.selected,manual_topics:16,scalar_assessments:14,transport_assessments:5,native_calls:0,executor_calls:0,lean_calls:0,finite_enumerations:0,author_replays:0,ancestor_replays:0,limitation:"Source review and literal comparisons do not establish Lean elaboration or new native admission."};
}
