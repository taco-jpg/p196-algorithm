function checkSevenMidpointIndependent433(I,U) {
  const observations=[],body_observations=[];
  const observe=(name,pass,detail)=>observations.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const get=r=>I.pool[I.roles[r]].body, obj=r=>JSON.parse(get(r));
  const identity=s=>U.rawIdentity(U.utf8Encode(s));
  const equal=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
  function declaration(s,name,priv=true) {
    const marker=(priv?"private theorem ":"theorem ")+name,start=s.indexOf(marker);
    if(start<0)throw Error("missing declaration "+name);
    const ends=["\nprivate theorem ","\ntheorem ","\n#print axioms ","\nend "].map(m=>s.indexOf(m,start+marker.length)).filter(n=>n>=0);
    return s.slice(start,ends.length?Math.min(...ends):s.length).trim();
  }
  function publicParts(s,name) {
    const d=declaration(s,name,false),start=("theorem "+name).length,c=d.indexOf(" :\n",start),p=d.indexOf(" := by\n",c+3);
    if(c<0||p<0)throw Error("public declaration delimiter");
    return {header:d.slice(start,c).trim(),type:d.slice(c+" :\n".length,p).trim(),proof:d.slice(p+" := by\n".length).trim()};
  }
  function auditParts(s) {
    return s.split("\nexample\n").slice(1).map(x=>{
      x=x.split("\n#print axioms ")[0].trim();
      const c=x.indexOf(" :\n"),p=x.indexOf(" :=\n",c+3);
      if(c<0||p<0)throw Error("direct imported audit delimiter");
      return {header:x.slice(0,c).trim(),type:x.slice(c+" :\n".length,p).trim(),proof:x.slice(p+" :=\n".length).trim()};
    });
  }
  const s=get("source"),audit=get("audit"),parent=get("parent_source"),donor=get("eight_source"),M=obj("map"),F=obj("first_complete"),Inv=obj("inverse"),Alias=obj("correction"),H=obj("author_complete_history"),R=obj("author_review");
  const P=publicParts(s,M.endpoint),Q=publicParts(parent,M.parent.endpoint),A=auditParts(audit),manual=I.independent_manual;
  for(const [sha,v] of Object.entries(I.pool)) {
    const r=identity(v.body);body_observations.push({git_blob:sha,record:r,pass:sha===r.computed_git_blob&&equal(r,v.record)});
  }
  observe("complete33 direct bodies authenticate",body_observations.length===33&&body_observations.every(x=>x.pass));
  observe("selected source/audit pins",I.roles.source==="b7444618fa2cb2dcdd828c64f67d4364fd47b044"&&I.roles.audit==="257e7821cab3a599f70b9fd5518ddf78d8effb82");
  observe("whole first complete selected pair",F.source.body===s&&F.audit.body===audit&&equal(F.source.record,identity(s))&&equal(F.audit.record,identity(audit)));
  observe("original8 full header literal",P.header===Q.header&&P.header===M.parent.header);
  observe("whole parent result retained",Q.type===M.parent.result.trim()&&P.type.includes(Q.type));
  observe("complete selected public result",P.type===M.public_result.trim());
  observe("only returned seven/midpoint conditions",M.new_caller_arguments.length===0&&M.returned_conditions[0]==="columnSum p L j=7"&&M.returned_conditions[1]==="L=2*j+3"&&P.type.endsWith(M.added_result.trim()));
  observe("one exact ordered parent call",P.proof.includes("have hParent := "+M.parent.endpoint+"\n    t ell W d e g hCommon hK3")&&P.proof.includes("refine ⟨hParent,?_⟩"));
  observe("same selected p/L/history operands",P.proof.includes("hParent.2 p L hHistory hEleven hcU hcT hcR hZero hGTen"));
  observe("same a/N/j obtained once and returned",P.proof.includes("obtain ⟨a,N,ha,hWidthA,hGrowA,hActualMap")&&P.proof.includes("j,hj4,hjL,hNot,hPrefix")&&P.proof.includes("hIncoming,hLower,hUpper,hNoSix,hRemaining,hSevenMid⟩"));
  observe("full8 audit header/type/application",A.length===2&&A[0].header===P.header&&A[0].type===P.type&&A[0].proof===M.endpoint+" t ell W d e g hCommon hK3");
  const extra="\n    (p : Nat→Nat) (L : Nat) (hHistory : EarlierHistory t W g p L)\n    (hEleven : columnSum g W 0=11)\n    (hcU : carry (columnSum p L) L=0)\n    (hcT : carry (T (columnSum p L) L) L=0)\n    (hcR : carry (R (columnSum p L) L) L=0)\n    (hZero : columnSum g W 1=0)\n    (hGTen : columnSum g W 2=10)";
  const ex=M.old_tail.indexOf("∃ (a : Nat→Nat)");
  const full17=(M.old_tail.slice(ex)+" ∧\n"+M.added_result).trim();
  observe("full17 exact header and full retained existential",A[1].header===P.header+extra&&ex>=0&&A[1].type===full17);
  observe("full17 exact endpoint application",A[1].proof==="("+M.endpoint+" t ell W d e g hCommon hK3).2\n    p L hHistory hEleven hcU hcT hcR hZero hGTen");
  observe("audit import/open/full axioms query",audit.startsWith("import "+M.module+"\n")&&audit.includes("open "+M.namespace)&&audit.includes("#print axioms "+M.endpoint));
  observe("twelve literal generic donor adapters",M.copied_declarations.length===12&&M.copied_declarations.every(x=>declaration(s,x.name)===x.body.trim()&&declaration(donor,x.name)===x.body.trim()));
  observe("generic common setup literal",P.proof.includes(M.generic_common_prefix)&&donor.includes(M.generic_common_prefix));
  observe("eight-specific theorem unused",!s.includes("import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenEightMidpointExclusion")&&!P.proof.includes("global_not_nine_three_nongrowing_zero_ten_eight_midpoint_exclusion"));
  observe("ten new helper bodies and independent assessments",M.new_helpers.length===10&&M.new_helpers.every(x=>declaration(s,x.name)===x.body.trim()&&manual.new_helpers.some(y=>y.name===x.name&&y.assessment)));
  observe("all twelve copied adapter assessments",manual.copied_adapter_assessments.length===12&&manual.copied_adapter_assessments.every(x=>M.copied_declarations.some(y=>y.name===x.name)&&x.assessment));
  observe("sixteen substantive manual topics",manual.topics.length===16&&manual.topics.every(x=>x.topic&&x.assessment));
  const raw=get("copied_declaration_donor");
  observe("literal retained row predicate inputs",raw.includes("(x=7 ∧ y=15 ∧ z=10 ∧ w=n ∧ h=0 ∧ k=0)")&&raw.includes("(x=7 ∧ y=16 ∧ z=13 ∧ w=n+6 ∧ h=1 ∧ k=1)")&&declaration(s,"seven_row_formulas").includes("y=15+h ∧ z=10+2*h+k ∧ w=4*h+2*k+n"));
  observe("literal growing exit atG6",raw.includes("(g≤8 ∧ e=g+10 ∧ c=0 ∧ b=0)")&&declaration(s,"seven_exit_six").includes("e=16 ∧ c=0 ∧ b=0"));
  observe("incoming N width and reflected A indices",P.proof.includes("seven_n_width N L j hWidthA hMid")&&P.proof.includes("rw [eight_a_back N L j hWidthA hMid]")&&P.proof.includes("rw [seven_a_after_index N j hNMid]"));
  observe("same A17 pair and exact output8",P.proof.includes("simpa only [hSeven] using hAValue")&&P.proof.includes("rw [eight_a_mirror L j hMid] at hs")&&P.proof.includes("change (A (j+1)+carry A (j+1))%10=8"));
  observe("U center16 from parent emission",P.proof.includes("have hUNext : u (j+1)=16")&&P.proof.includes("simpa only [hSeven,hAOutput,hABNext] using hIncoming"));
  observe("odd central carry identities for U/T/R",["u","(T u L)","(R u L)"].every(q=>P.proof.includes("eight_center_back "+q+" L j hMid")));
  observe("three actual central emissions",P.proof.includes("eight_center_emission u L j hu hMid hcU")&&P.proof.includes("eight_center_emission (T u L) L j hT hMid hcT")&&P.proof.includes("eight_center_emission (R u L) L j hR hMid hcR"));
  observe("departure and center correlated values",P.proof.includes("have hTCurrent : T u L j=16")&&P.proof.includes("have hRCurrent : R u L j=13")&&P.proof.includes("have hGCurrent : G j=6")&&P.proof.includes("have hTNext : T u L (j+1)=12")&&P.proof.includes("have hRNext : R u L (j+1)=6")&&P.proof.includes("have hGNext : G (j+1)=14"));
  observe("same Q-to-G finite history map",P.proof.includes("have hWL : W=L := hWidth.symm.trans hWidthZero")&&P.proof.includes("rw [hQMap (j+1) hNextL,hRNext,hRLow] at he"));
  observe("current-low growing balance reused",declaration(s,"exit_growing_balance").includes("q i+q (i-1)+carry q i+backCarry q L i")&&P.proof.includes("G (j+1)+G j+carry G (j+1)+backCarry G L (j+1)"));
  observe("exact E11 equation operands",P.proof.includes("rw [hGLOut,hGBCurrent,hGNext,hGCurrent,hGLNext,hGBNext] at hENextEquation")&&P.proof.includes("seven_e_eleven (E (j+1)) hENextEquation"));
  observe("literal Entry width/map and Profiled source",get("entry").includes("incoming_width : W + 1 = L")&&P.proof.includes("have hEll : L+1=ell := hfull.previous.original.entry.incoming_width")&&P.proof.includes("hfull.previous.original.entry.incoming_columns"));
  observe("E clock and nongrowth internally supplied",P.proof.includes("hLater (t-3+1) (Nat.lt_succ_self (t-3)) (eight_e_clock t hCommon.1)\n        e ell hProfile.run.start"));
  observe("both E center entries and exact mirror",P.proof.includes("rw [eight_e_center_mirror ell j hEllMid] at hs")&&P.proof.includes("have hESecond : E (j+2)=11"));
  observe("V13 and central pair4 from same E row",P.proof.includes("rw [eight_e_previous_mirror ell j hEllMid,hEj,hEL,hELThird] at he")&&P.proof.includes("have hVCurrent : V j=13")&&P.proof.includes("have hVNext : V (j+1)=4")&&P.proof.includes("have hVSecond : V (j+2)=4"));
  observe("V incoming carry only bounded bit",P.proof.includes("seven_thirteen_carry (carry V j)")&&P.proof.includes("carry_bounded V ell hV.2.2.1 j (Nat.le_of_lt hERoom.1)"));
  observe("actual ThreeProfile guard conversion",P.proof.includes("(hProfile.three (by rfl) (j+1) hERoom.2.1).1")&&P.proof.includes("(carry E (j+1)+carry E (j+2))\n      (carry V (j+1)+carry V (j+2))"));
  observe("guard11 with inlets2/1 is permitted",get("double").includes("(a % 5 = 1 ∧ 2 * s + t ≤ 5)")&&P.proof.includes("have hGuardValue : DoubleLowGuard 11 2 1"));
  observe("even-center E and V reflected carries",P.proof.includes("(seven_even_center_back E ell j hEllMid).trans hELSecond")&&P.proof.includes("(seven_even_center_back V ell j hEllMid).trans hVLSecond"));
  observe("nine interval excludes only central pair inside3..N-4",declaration(s,"seven_nine_interval").includes("∀ k, 3≤k → k≤N-4 → k≠j → k≠j+1 → q k=9")&&P.proof.includes("seven_nine_interval A N j hA hNMid hj4 hAThree hAPrefix"));
  observe("nine interval uses original prefix projection and symmetry",P.proof.includes("(hPrefix k hk hjk).2.2.2.2")&&declaration(s,"seven_nine_interval").includes("(hq.2.2.2.1 k hAfter.2.2).trans"));
  observe("full42-field constructor retained",P.proof.includes("exact ⟨hNMid,hACurrent,hANext,hAOutput,hAOut,hABNext,hABAfter,\n      hUNext,hTCurrent,hRCurrent,hGCurrent,hTNext,hRNext,hGNext,\n      hUOut,hTLow,hTOut,hRLow,hROut,hBU,hBT,hBR,\n      hEj,hENext,hESecond,hGLNext,hGLOut,hGBCurrent,hGBNext,\n      hELNext,hELSecond,hELThird,hVCurrent,hVNext,hVSecond,\n      hVLNext,hVLSecond,hVLThird,hEBSecond,hVBSecond,hGuardValue,hANines⟩"));
  const code=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  observe("no new induction/find/native/placeholder",!/\b(induction|sorry|admit|axiom|native_decide|unsafe)\b/.test(code)&&!code.includes("Nat.find")&&!code.includes("Nat.strongRecOn"));
  let inverseOK=true,stageCount=0,positionCount=0;
  for(const pair of Inv.pairs) {
    let current=Inv.bodies[pair.before.computed_git_blob].body;
    for(const st of pair.stages) {
      stageCount++;
      inverseOK=inverseOK&&identity(current).computed_git_blob===st.before;
      for(const sp of st.spans) {
        positionCount++;
        inverseOK=inverseOK&&current.slice(sp.offset_utf16,sp.offset_utf16+sp.before.length)===sp.before;
        current=current.slice(0,sp.offset_utf16)+sp.after+current.slice(sp.offset_utf16+sp.before.length);
      }
      inverseOK=inverseOK&&current===Inv.bodies[st.after].body;
    }
    inverseOK=inverseOK&&equal(identity(current),pair.after);
    for(const st of [...pair.stages].reverse()) {
      for(const sp of [...st.spans].reverse()) {
        inverseOK=inverseOK&&current.slice(sp.offset_utf16,sp.offset_utf16+sp.after.length)===sp.after;
        current=current.slice(0,sp.offset_utf16)+sp.before+current.slice(sp.offset_utf16+sp.after.length);
      }
      inverseOK=inverseOK&&current===Inv.bodies[st.before].body;
    }
    inverseOK=inverseOK&&equal(identity(current),pair.before);
  }
  observe("complete2/3/3/4 inverse both directions",inverseOK&&Inv.pairs.length===2&&stageCount===3&&positionCount===3&&Object.keys(Inv.bodies).length===4);
  const b=Alias.before.body,span=Alias.span;
  observe("exact sole prepublication alias-span correction",b.slice(span.offset_utf16,span.offset_utf16+span.before.length)===span.before&&b.slice(0,span.offset_utf16)+span.after+b.slice(span.offset_utf16+span.before.length)===s&&Alias.after.body===s);
  observe("public type unchanged by alias correction",publicParts(b,M.endpoint).header===P.header&&publicParts(b,M.endpoint).type===P.type);
  const hStart=P.proof.indexOf("have hSevenMid :"),hEnd=P.proof.indexOf(" := by\n",hStart),localType=P.proof.slice(hStart,hEnd);
  observe("local type no out-of-scope G/E/V aliases",hStart>=0&&hEnd>hStart&&!/\b[GEV]\b/.test(localType)&&P.proof.indexOf("let G := columnSum g L",hEnd)>hEnd);
  observe("qualified author failure/focus history preserved",R.result.first.pass===154&&R.result.first.fail===1&&R.result.focused.pass===9&&R.result.whole_replays===0&&H.counts.whole_source_comparisons===1&&H.counts.focused_source_comparisons===1&&H.counts.corrected_whole_comparisons===0);
  observe("closed parent source peer is directly held",I.roles.parent_peer_index==="b498878116eefa4db76199978f7fc8df23d5430c"&&I.roles.parent_peer_review==="6ec645c23e7a069f24f89d15d0b1134b59277e0e");
  observe("authorship and source-only limits explicit",manual.disclosure.includes("authored the earlier uniform zeroTen")&&I.no_replays.native===0&&I.no_replays.author===0&&I.no_replays.ancestor===0&&I.no_replays.finite_enumeration===0);
  return {schema:"p196.zero-ten-seven-midpoint.independent433.comparison.v1",status:observations.every(x=>x.pass)?"PASS":"FAIL",total:observations.length,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass),observations,body_observations,selected:{source:I.pool[I.roles.source].record,audit:I.pool[I.roles.audit].record},native:0,author_gate_replay:0,ancestor_gate_replay:0};
}
