function verifyOriginalNineEightSource437(I,U){
  const checks=[];
  const ck=(name,pass,details)=>checks.push({name,pass:!!pass,...(details===undefined?{}:{details})});
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const get=role=>{const sha=I.roles[role];const w=I.pool[sha];if(!w||typeof w.body!=="string")throw Error("Missing complete role "+role);return w;};
  for(const [sha,w] of Object.entries(I.pool)){
    const r=U.rawIdentity(U.utf8Encode(w.body,33554432));
    ck("whole body "+sha,r.computed_git_blob===sha&&same(r,w.record));
  }
  ck("selected source pin",I.roles.source==="ad6810b0163d8034cee6514b5ab9d9a53202ec32");
  ck("selected audit pin",I.roles.audit==="58a79231486a3b5d06b96cc5f2ab9d39df843560");
  ck("whole input body count",Object.keys(I.pool).length===36);
  const P=Function(get("parser").body+";return parseDH16Declaration;")();
  const S=get("source").body,A=get("audit").body,M=JSON.parse(get("operand_map").body);
  const C=JSON.parse(get("creation_inverse").body),D=JSON.parse(get("donor_provenance").body);
  const L=JSON.parse(get("manual_ledger").body),H=JSON.parse(get("source_construction_history").body);
  const selected=P(S,I.endpoint);
  const parent=P(get("canonical_donor").body,"global_not_nine_three_nongrowing_without_eleven");
  ck("original8 literal header",selected.header===parent.header&&selected.args.length===8);
  ck("whole parent result retained",selected.result.startsWith("("+parent.result+") ∧"));
  ck("complete expected result",selected.result===M.public_result);
  let n=0;const named=A.replace(/^example\b/gm,()=>"theorem audit_"+n++);
  ck("two full imported audits",n===2);
  const a0=P(named,"audit_0"),a1=P(named,"audit_1");
  ck("full8 audit type",a0.header===selected.header&&a0.result===selected.result&&a0.args.length===8);
  ck("full17 audit payload",a1.result===M.payload&&a1.args.length===17);
  ck("full8 audit call",a0.proof==="by\n  exact "+I.endpoint+" t ell W d e g hCommon hK3");
  ck("full17 audit call",a1.proof==="by\n  exact ("+I.endpoint+" t ell W d e g hCommon hK3).2\n    p L hHistory hEleven hcU hcT hcR hGNine hUEight");
  ck("source query exact",(S.match(/^#print axioms /gm)||[]).length===1&&S.includes("#print axioms "+I.endpoint));
  ck("imported query exact",(A.match(/^#print axioms /gm)||[]).length===1&&A.includes("#print axioms "+I.namespace+"."+I.endpoint));
  ck("parent import",S.startsWith("import P196.Direct196Nongrowth.K3NotNineThreeNongrowingElevenExclusion\n"));
  ck("parent has direct incoming18 import",get("canonical_donor").body.includes("import P196.Direct196Nongrowth.IncomingOneEightThirdUpper"));
  ck("matched-offset import",S.includes("import P196.Direct196Nongrowth.GrowingMatchedOffset\n"));
  ck("both support namespaces",S.includes("open P196.Actual196NongrowthAdjacency.OuterElevenSupport\n")&&S.includes("open P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport\n"));
  ck("original parent call",(selected.proof.match(/\bglobal_not_nine_three_nongrowing_without_eleven\b/g)||[]).length===1);
  ck("one admitted full6 call",(S.match(/\bincoming_one_eight_third_upper\b/g)||[]).length===1);
  ck("two offset applications",(S.match(/\bphysical_matched_growing_offset\b/g)||[]).length===2);
  ck("full6 actual operands",S.includes("A N hA hN ((hActualMap 0 (by omega)).trans hU0)\n      ((hActualMap 1 (by omega)).trans hUEight)"));
  ck("initial offset7 operands",S.includes("a N 1 1 7 1 ha ⟨by decide,by omega⟩ hGrow"));
  ck("second positive offset operands",S.includes("a N 2 7 (x-7) (backCarry a N 1) ha ⟨by decide,by omega⟩ hGrow"));
  ck("actual t-7 construction",S.includes("DecimalWidthGrowth.numeric196_width_bounds (t-7)")&&S.includes("Canonical (step (orbit 196 (t-7))) p L"));
  ck("actual bounded next map",S.includes("have hActualMap : ∀ m, m<L → nextColumns A N m=u m :="));
  ck("exact width orientation",S.includes("change (iterPairs u L 3).1=W at hWidthHistory")&&S.includes("using hNL.symm"));
  ck("original ThirdData fixed inlets",S.includes("have hThird : ThirdData 8 17 14 1 0 1"));
  ck("explicit12-field reconstruction",S.includes("⟨hU2Bound,hT2Bound,hR2Bound,hh,hk,hj,h0,he,h1,hf,h2,hg⟩ hUUpper hNoQ"));
  ck("nine literal declarations",D.literal_declarations.length===9);
  for(const c of D.literal_declarations){
    ck("literal declaration "+c.name,P(S,c.name).declaration===c.declaration&&P(get(c.donor).body,c.name).declaration===c.declaration);
  }
  const adapted=D.adapted_private;let state=adapted.before;
  for(let i=0;i<adapted.stages.length;i++){
    const st=adapted.stages[i];
    const next=state.slice(0,st.at)+st.after+state.slice(st.at+st.before.length);
    ck("matched helper adaptation "+i,state===st.before_body&&state.slice(st.at,st.at+st.before.length)===st.before&&next===st.after_body);
    state=next;
  }
  ck("matched helper selected body",adapted.stages.length===4&&state===adapted.after&&P(S,"incoming_one_eight_match").declaration===state);
  ck("17 new scalar assessments",L.new_scalar_helpers.length===17);
  for(const h of L.new_scalar_helpers){
    const d=P(S,h.name);
    const natCount=[...d.header.matchAll(/\(([^():]+)\s*:\s*Nat\s*\)/g)].flatMap(m=>m[1].trim().split(/\s+/)).length;
    ck("scalar contract "+h.name,d.header===h.header&&d.result===h.result&&natCount===h.nat_variables&&natCount<=5&&typeof h.assessment==="string"&&h.assessment.length>0);
  }
  ck("18 manual topics",L.topics.length===18&&L.topics.every(x=>x.status==="MANUAL_SOURCE_REVIEW"&&x.compiled===false));
  ck("exact11 row groups",M.row_groups===11&&M.necessary_scalar_tuples===16&&M.rows_generic.split(" ∨\n").length===11);
  ck("row assembly full result",P(S,"second_eight_rows").result===M.rows_generic);
  ck("row assembly has no solver",!/\bomega\b|\bdecide\b/.test(P(S,"second_eight_rows").proof.replace(/by rw \[hY\]; decide/g,"")));
  ck("unique nine tuple",same(M.unique_nine_row,{values:[13,6,14,9],ordinary3:[1,0,1],reflected3:[0,1,0]}));
  ck("full returned A phases",selected.result.includes("columnSum a N 1=7+9*backCarry (columnSum a N) N 1")&&selected.result.includes("columnSum a N 2=(u 2-7)+9*backCarry (columnSum a N) N 2"));
  ck("current reflected G join",S.includes("hGBack1Eq.trans (scalar_nine_bit (backCarry G W 2) hGBack2Bit)")&&S.includes("hG1,hGLow2,hGBackJoin] at hBalance"));
  ck("guard1 carries explicit",S.includes("scalar_guard_two _ _ hFirstGuard")&&S.includes("simpa only [Nat.zero_add] using hZeroSum"));
  ck("reflected E2 to E3",S.includes("hEBack2Eq.trans (scalar_nine_bit (backCarry E (W+1) 3) hEBack3Bit)"));
  ck("guard2 low zero contradiction",S.includes("Nat.zero_ne_one (scalar_guard_nine_first 0")&&S.includes("[hETwoNine,hELow2,hEBack3,Nat.zero_add]"));
  ck("guard mirror exact",S.includes("ell-1-m=ell-(m+1)")&&same(M.guards.columns,[1,2])&&!M.guards.caller_guard_added);
  ck("no following-column exclusion",selected.result.includes("G 2≠18")&&!/G q≠18/.test(selected.result));
  ck("all three initial reflected bits",selected.result.includes("carry u (L-2)=1")&&selected.result.includes("carry (T u L) (L-2)=0")&&selected.result.includes("carry (R u L) (L-2)=1"));
  ck("all following bit bounds",selected.result.includes("h≤1 ∧ k≤1 ∧ j≤1"));
  ck("ordinary3 equations",selected.result.includes("carry u 3=u 2/10")&&selected.result.includes("carry (T u L) 3=(T u L 2+1)/10")&&selected.result.includes("carry (R u L) 3=1"));
  const admission=JSON.parse(get("incoming18_admission").body);
  ck("incoming18 exact scoped admission",admission.status==="ROOT_SCOPED_ADMITTED_EXACT_CONDITIONAL_THEOREM"&&admission.source.git_blob===I.roles.incoming18&&admission.audit.git_blob===I.roles.incoming18_audit&&admission.full_arity===6);
  ck("incoming18 width3 type",P(get("incoming18").body,"incoming_one_eight_third_upper").header.includes("(hN : 3≤N)"));
  ck("full14 offset interface",P(get("offset").body,"physical_matched_growing_offset").args.length===14);
  ck("offset1to8 retained",P(get("offset").body,"physical_matched_growing_offset").header.includes("(hOffset : 1≤c ∧ c≤8)"));
  const code=S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  ck("no proof placeholder",!/\b(?:sorry|admit|sorryAx|native_decide|unsafe)\b|^\s*axiom\b/m.test(code));
  ck("no Nat.find or new induction",!/\bNat\.find|\binduction\b/.test(code));
  ck("source-only qualification",S.includes("SOURCE_ONLY_UNCOMPILED")&&I.execution_before.native===0&&I.execution_before.ancestor_gate===0);
  ck("complete creation counts",C.files===2&&C.stages===3&&C.positions===3&&C.pairs.length===2);
  let stageCount=0,spanCount=0;
  for(const pair of C.pairs){
    let state=pair.before===null?"":C.bodies[pair.before.computed_git_blob].body;
    for(const st of pair.stages){
      stageCount++;
      ck("creation before "+stageCount,st.before===null?state==="":U.rawIdentity(U.utf8Encode(state)).computed_git_blob===st.before.computed_git_blob);
      let next=state;
      for(const sp of st.spans){
        spanCount++;
        ck("creation exact span "+spanCount,next.slice(sp.position,sp.position+sp.before.length)===sp.before);
        next=next.slice(0,sp.position)+sp.after+next.slice(sp.position+sp.before.length);
      }
      ck("creation after "+stageCount,next===C.bodies[st.after.computed_git_blob].body&&U.rawIdentity(U.utf8Encode(next)).computed_git_blob===st.after.computed_git_blob);
      state=next;
    }
    ck("creation selected path "+pair.path,U.rawIdentity(U.utf8Encode(state)).computed_git_blob===pair.after.computed_git_blob);
    for(const st of [...pair.stages].reverse()){
      for(const sp of [...st.spans].reverse()){
        if(state.slice(sp.position,sp.position+sp.after.length)!==sp.after)throw Error("inverse span");
        state=state.slice(0,sp.position)+sp.before+state.slice(sp.position+sp.after.length);
      }
    }
    ck("creation inverse empty "+pair.path,state==="");
  }
  ck("exact3 stage/span totals",stageCount===3&&spanCount===3);
  ck("construction retains first pair",H.before.record.computed_git_blob===I.roles.first_source&&H.after.record.computed_git_blob===I.roles.source&&H.audit.record.computed_git_blob===I.roles.audit);
  ck("no inferred compiler failure",H.compiler_failure_claimed===false&&H.execution.native===0);
  ck("source preseal only one span",H.before.body.slice(H.span.position,H.span.position+H.span.before.length)===H.span.before&&H.before.body.slice(0,H.span.position)+H.span.after+H.before.body.slice(H.span.position+H.span.before.length)===H.after.body);
  ck("first/final public type literal",P(H.before.body,I.endpoint).type===selected.type);
  const failures=checks.filter(x=>!x.pass);
  return{schema:"p196.nine_eight.source_comparison.v1",status:failures.length?"FAIL_SOURCE_ONLY":"PASS_SOURCE_ONLY_UNCOMPILED",checks,check_count:checks.length,passed:checks.length-failures.length,failures,source:I.roles.source,audit:I.roles.audit,native_invocations:0,ancestor_gate_invocations:0,scope_limit:"Byte/interface/source-review evidence only; not Lean elaboration or mathematical admission."};
}
