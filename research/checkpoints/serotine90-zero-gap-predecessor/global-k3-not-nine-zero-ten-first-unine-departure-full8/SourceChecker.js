function checkZeroTenFirstUNineDepartureSource433(I,U){
  const observations=[];
  const observe=(id,fn)=>{
    try { const result=fn(); observations.push({id,pass:result===true,evidence:result===true?null:result}); }
    catch(e){observations.push({id,pass:false,error:String(e)});}
  };
  const role=r=>I.pool[I.roles[r]];
  const body=r=>role(r).body;
  const norm=s=>s.replace(/\s+/g," ").trim();
  const identity=s=>U.rawIdentity(U.utf8Encode(s,33554432));
  const sameRecord=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
  function theorem(s,name){
    const marker="theorem "+name,start=s.indexOf(marker),cut=s.indexOf(" := by",start);
    if(start<0||cut<0)throw Error("theorem boundary "+name);
    const all=s.slice(start+marker.length,cut),colon=all.indexOf(" :\n");
    if(colon<0)throw Error("theorem type boundary "+name);
    return {header:all.slice(0,colon).trim(),type:all.slice(colon+3).trimEnd(),proof:s.slice(cut+6,s.indexOf("\n#print axioms",cut))};
  }
  function declaration(s,name){
    const marker="private theorem "+name,start=s.indexOf(marker);
    if(start<0)throw Error("private declaration "+name);
    const end=s.indexOf("\n\n",start);
    return s.slice(start,end<0?s.length:end).trimEnd();
  }
  function groups(s){
    const out=[];let depth=0,start=-1;
    for(let i=0;i<s.length;i++){
      if(s[i]==="("){if(depth===0)start=i+1;depth++;}
      else if(s[i]===")"){depth--;if(depth===0&&start>=0){const g=s.slice(start,i),p=g.indexOf(":");if(p>=0)out.push({names:g.slice(0,p).trim().split(/\s+/),type:g.slice(p+1).trim()});}}
    }return out;
  }
  function examples(s){
    const starts=Array.from(s.matchAll(/^example\b/gm),m=>m.index),out=[];
    for(let n=0;n<starts.length;n++){
      const b=s.slice(starts[n],n+1<starts.length?starts[n+1]:s.indexOf("\n#print axioms",starts[n]));
      const colon=b.indexOf(" :\n"),assign=b.indexOf(" :=\n");
      if(colon<0||assign<0)throw Error("audit example boundary");
      out.push({header:b.slice(7,colon).trim(),type:b.slice(colon+3,assign).trim(),application:b.slice(assign+4).trim()});
    }return out;
  }
  function stripComments(s){
    let out="",i=0,depth=0;
    while(i<s.length){
      if(depth>0){if(s.slice(i,i+2)==="/-"){depth++;i+=2;}else if(s.slice(i,i+2)==="-/"){depth--;i+=2;}else{if(s[i]==="\n")out+="\n";i++;}}
      else if(s.slice(i,i+2)==="/-"){depth=1;i+=2;}
      else if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n")i++;}
      else {out+=s[i++];}
    }
    if(depth)throw Error("unclosed Lean comment");
    return out;
  }
  const S=body("source"),A=body("audit"),E=I.expectations;
  const M=JSON.parse(body("manual")),Map=JSON.parse(body("operand_map"));
  for(const [git,p] of Object.entries(I.pool)){
    observe("whole-body:"+git,()=>git===p.record.computed_git_blob&&sameRecord(identity(p.body),p.record));
  }
  observe("selected-source-pin",()=>I.roles.source==="b7dfa8a347d28419d4df3119cf348f3fb163b0df");
  observe("selected-audit-pin",()=>I.roles.audit==="ecbb00e41ce6053d9831e7ac492f7e0532026fa4");
  observe("all-direct-role-bodies-present",()=>Object.values(I.roles).every(g=>typeof I.pool[g]?.body==="string"));
  const T=theorem(S,E.endpoint),P=theorem(body("parent_source"),"global_not_nine_three_nongrowing_zero_ten_fourth_profile");
  observe("original8-header-literal",()=>T.header===P.header&&T.header===E.original_header.trim());
  observe("original8-binder-count",()=>groups(T.header).reduce((a,g)=>a+g.names.length,0)===8);
  observe("whole-parent-conclusion-literal",()=>T.type.trimStart().startsWith("("+P.type.trimStart()+") ∧\n"));
  observe("whole-selected-full-type",()=>T.type.trim()===E.full_type);
  observe("inherited-type-reference",()=>P.type.trim()===E.parent_type.trim());
  observe("parent-called-once",()=>T.proof.split("global_not_nine_three_nongrowing_zero_ten_fourth_profile").length-1===1);
  observe("whole-parent-first-conjunct",()=>T.proof.includes("refine ⟨hOld,?_⟩"));
  observe("no-added-U2-selection",()=>T.proof.includes("intro p L hHistory hEleven hcU hcT hcR hZero hGTen")&&!E.consequent.includes("columnSum p L 2=10 →"));
  const ex=examples(A);
  observe("three-complete-audits",()=>ex.length===3);
  for(let i=0;i<3;i++){
    observe("audit-header:"+E.audits[i].arguments,()=>ex[i].header===E.audits[i].header.trim());
    observe("audit-binders:"+E.audits[i].arguments,()=>groups(ex[i].header).reduce((n,g)=>n+g.names.length,0)===E.audits[i].arguments);
    observe("audit-full-type:"+E.audits[i].arguments,()=>ex[i].type===E.audits[i].type.trim());
    observe("audit-application:"+E.audits[i].arguments,()=>ex[i].application===E.audits[i].application);
  }
  observe("audit-import",()=>A.startsWith("import "+E.module+"\n"));
  observe("literal-source-imports",()=>S.startsWith("import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenFourthProfile\nimport P196.Direct196Nongrowth.IncomingOneSevenTenFourteenFifthUpper\n"));
  observe("source-and-audit-axiom-queries",()=>[S,A].every(x=>x.includes("#print axioms "+E.endpoint)));
  observe("selected-source-options",()=>["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(x=>S.includes(x)));
  observe("no-proof-bypass-tokens",()=>[S,A].every(x=>!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(stripComments(x))));
  observe("public-proof-solver-free",()=>!/\b(omega|unfold)\b/.test(stripComments(T.proof)));
  const names=Array.from(S.matchAll(/^private theorem ([A-Za-z0-9_]+)\b/gm),m=>m[1]);
  observe("all52-private-declarations-assessed",()=>names.length===52&&JSON.stringify(names)===JSON.stringify(E.private_names)&&JSON.stringify(names)===JSON.stringify(M.private_declarations.map(x=>x.name)));
  observe("manual-assessments-present",()=>M.private_declarations.every(x=>typeof x.assessment==="string"&&x.assessment.trim()!==""&&x.assessment!=="MISSING"));
  observe("manual-source-locations",()=>M.private_declarations.every(x=>S.slice(x.source_offset,x.source_offset+x.source_length)===declaration(S,x.name)));
  const scalarCounts=M.private_declarations.filter(x=>x.kind==="small arithmetic implication").map(x=>{
    const b=declaration(S,x.name),h=b.slice(0,b.indexOf(":="));
    return {name:x.name,nat_values:groups(h).filter(g=>g.type==="Nat").reduce((n,g)=>n+g.names.length,0)};
  });
  observe("new-small-arithmetic-max5",()=>scalarCounts.every(x=>x.nat_values<=5));
  observe("seven-value-row-assembly-solver-free",()=>!/\bomega\b/.test(declaration(S,"exit_coupled_rows")));
  for(const c of Map.copies){
    observe("literal-copy:"+c.name,()=>declaration(S,c.name)===declaration(I.pool[c.donor].body,c.name));
  }
  observe("literal-incoming-outer-span",()=>S.includes(Map.literal_outer_span.body)&&body("incoming_source").includes(Map.literal_outer_span.body));
  observe("incoming-selected-audit",()=>I.roles.incoming_audit==="2944ed64771381f38f7e9ff10bd9b77fabda0deb");
  observe("incoming-full8-api",()=>norm(body("incoming_source")).includes("theorem incoming_one_seven_ten_fourteen_fifth_upper (a : Nat→Nat) (N : Nat)")||/theorem incoming_one_seven_ten_fourteen_fifth_upper\b/.test(body("incoming_source")));
  observe("incoming-exact8-operands",()=>S.includes("incoming_one_seven_ten_fourteen_fifth_upper A N hA hN5\n    ((hActualMap 0 hu.1).trans hU0)\n    ((hActualMap 1 (index_one_lt L hL3)).trans hU1)\n    ((hActualMap 2 (index_two_lt L hL3)).trans hUTen)\n    ((hActualMap 3 hI3).trans hU3)"));
  observe("incoming-eight-port-destructure",()=>S.includes("⟨hATwo,hAThree,hALowThree,hALowFour,hABTwo,hABThree,hABFour,_hOutputFour⟩"));
  observe("actual-predecessor-clock",()=>S.includes("numeric196_width_bounds (t-7)")&&S.includes("rw [fourth_predecessor_clock t ht]"));
  observe("canonical-bounded-map",()=>S.includes("(hRep i hiNext).symm.trans (hSame i hiNext)")&&S.includes("have hActualMap : ∀ i, i<L →"));
  observe("same-U-width",()=>S.includes("have hWL : W=L := hWidth.symm.trans hWidthZero")&&S.includes("subst W"));
  observe("incoming-growing-width",()=>S.includes("have hWidthA : N+1=L := by")&&S.includes("simpa only [nextWidth,hGrowA,Nat.one_ne_zero,if_false] using hNL"));
  observe("entry-width-direction",()=>body("entry").includes("incoming_width : W + 1 = L")&&S.includes("have hEll : L+1=ell := hfull.previous.original.entry.incoming_width"));
  observe("complete-profile-join",()=>body("full_profiled").includes("profiled : ProfiledRun")&&S.includes("hfull.previous.original.entry.full.profiled"));
  observe("profile-three-api",()=>body("profiled_frontier").includes("three : k = 3 → ThreeProfile L e")&&S.includes("hProfile.three (by rfl) j hRoom.2.2.2"));
  observe("current-carry-growing-balance",()=>S.includes("q i+q (i-1)+carry q i+backCarry q L i := by")&&norm(body("foundation")).includes("q i + q (i - 1) + carry q i + carry q (L - i)"));
  observe("finite-witness-symmetry",()=>S.includes("have hEnd : u (L-2)=7")&&S.includes("hu.2.2.2.1 1 (by omega)"));
  observe("least-departure-api",()=>["Nat.find hExists","Nat.find_spec hExists","Nat.find_min' hExists","Nat.strongRecOn"].every(x=>S.includes(x)&&body("nat_api_donor").includes(x)));
  observe("joint-inlet-base-and-step",()=>S.includes("have hInitial : JointInlet A u G E N L 4")&&S.includes("private theorem advance_joint_inlet")&&S.includes("have hi : k-1+1=k := by omega"));
  observe("least-departure-room-bound",()=>E.payload.includes("∃ j, 4≤j ∧ j≤L-2 ∧ columnSum p L j≠9"));
  observe("same-prefix-five-functions",()=>E.payload.includes("columnSum p L k=9 ∧ T (columnSum p L) L k=9 ∧\n          R (columnSum p L) L k=9 ∧ columnSum g W k=9 ∧ columnSum a N k=9"));
  observe("same-incoming-departure",()=>E.payload.includes("columnSum a N j=columnSum p L j+10 ∧ carry (columnSum a N) (j+1)=1"));
  observe("ten-coupled-row-families",()=>S.slice(S.indexOf("def ZeroTenDepartureRows"),S.indexOf("/-- Exact growing")).split("(x=").length-1===10);
  observe("four-U-departure-values",()=>E.payload.includes("columnSum p L j=4 ∨ columnSum p L j=6 ∨\n          columnSum p L j=7 ∨ columnSum p L j=8"));
  observe("free-next-R-bit-retained",()=>E.payload.includes("backCarry (R (columnSum p L) L) L (j+1)≤1"));
  observe("growing-nine-both-phases",()=>S.includes("(g=9 ∧ c=1 ∧ ((b=0 ∧ e=9) ∨ (b=1 ∧ e=0)))"));
  observe("inherited-E-exclusions",()=>["hProfileJ.2.2.1","hProfileJ.2.2.2.1","hProfileJ.2.2.2.2.1","hProfileJ.2.2.2.2.2"].every(x=>S.includes(x)));
  observe("actual-guard-inlet-normalization",()=>S.includes("rw [exit_back_index ell j] at hGuard")&&S.includes("rw [hEL,Nat.zero_add] at hGuard"));
  observe("explicit-G-exclusions",()=>E.payload.includes("columnSum g W j≠3 ∧ columnSum g W j≠8 ∧ columnSum g W j≠12"));
  observe("no-added-guard-header",()=>!T.header.includes("Guard")&&T.header===P.header);
  observe("no-contradiction-conclusion",()=>!/\bFalse\b/.test(E.payload));
  function replay(inv,label){
    for(const [g,p] of Object.entries(inv.pool))observe(label+":whole:"+g,()=>sameRecord(identity(p.body),p.record)&&g===p.record.computed_git_blob);
    const apply=(s,changes)=>{
      for(const c of changes){if(s.slice(c.offset,c.offset+c.remove.length)!==c.remove)throw Error("span mismatch");s=s.slice(0,c.offset)+c.insert+s.slice(c.offset+c.remove.length);}
      return s;
    };
    for(const p of inv.pairs){
      let b=inv.pool[p.original].body;
      for(const st of p.stages){const next=apply(b,st.forward);observe(label+":forward:"+st.id,()=>next===inv.pool[st.after].body);b=next;}
      observe(label+":selected:"+p.id,()=>b===inv.pool[p.selected].body);
      for(const st of p.stages.slice().reverse()){const next=apply(b,st.reverse);observe(label+":reverse:"+st.id,()=>next===inv.pool[st.before].body);b=next;}
      observe(label+":original:"+p.id,()=>b===inv.pool[p.original].body);
    }
  }
  const inverse=JSON.parse(body("inverse")),delta=JSON.parse(body("helper_delta"));
  observe("additive-inverse-counts",()=>JSON.stringify(inverse.counts)===JSON.stringify({pairs:2,stages:2,positions:2,pooled_bodies:3}));
  replay(inverse,"creation");
  observe("prepublication-helper-counts",()=>JSON.stringify(delta.counts)===JSON.stringify({pairs:1,stages:1,positions:1,pooled_bodies:2}));
  replay(delta,"prepublication");
  observe("actual-helper-bound-at-call",()=>S.includes("(hu : u≤8) (ha : a≤18) (hn : n≤1)")&&S.includes("hUSmall (ha.2.2.1 i hiA)"));
  const H=JSON.parse(body("history")),FC=JSON.parse(body("first_complete"));
  observe("firstpair-selection-unchanged",()=>FC.source.record?.computed_git_blob===I.roles.source||FC.source.computed_git_blob===I.roles.source);
  observe("first-fetch-history-preserved",()=>H.events.some(x=>x.kind==="incoming_peer_first_blob_fetch"&&x.outcome==="FAILED"&&x.retries_of_same_blob_fetch===0));
  observe("late-committed-peer-custody",()=>I.roles.incoming_peer_review==="88209caad10a2f72fa57fe2c90cbdb73530f1f63"&&I.qualifications.late_incoming_peer.good===true);
  observe("parent-peer-custody-qualified",()=>H.prior_status.parent_peer.custody.includes("References only"));
  observe("prepublication-correction-preserved",()=>H.events.some(x=>x.kind==="manual_helper_correction"&&x.declaration==="exit_incoming_departure"));
  observe("source-only-counters",()=>Object.values(I.execution_before).every(x=>x===0));
  const failed=observations.filter(x=>!x.pass);
  return {schema:"p196-zero-ten-first-unine-source-checks433-v1",status:failed.length?"FAIL_SOURCE_COMPARISON":"PASS_SOURCE_COMPARISON",selected:{source:role("source").record,audit:role("audit").record},observations,counts:{total:observations.length,passed:observations.length-failed.length,failed:failed.length,whole_direct_bodies:Object.keys(I.pool).length,private_declarations:names.length,manual_topics:M.topics.length},scalar_value_counts:scalarCounts,failed,scope:"One bounded source/API and whole-byte comparison; not Lean compilation or a mathematical acceptance gate.",execution:{lean:0,native:0,finite_enumeration:0,ancestor_gate:0,fixture:0}};
}