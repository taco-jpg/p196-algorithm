function compareG1NineFourPrefixSource437(I,U){
 const checks=[];
 const norm=s=>String(s).replace(/\s+/g,"");
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const C=(id,pass,detail)=>checks.push({id,pass:Boolean(pass),detail});
 const id=w=>w.record??w;
 const rid=w=>U.rawIdentity(U.utf8Encode(w.body,33554432));
 const sameId=(a,b)=>["bytes","computed_git_blob","sha256"].every(k=>id(a)[k]===id(b)[k]);
 try{
  const role=n=>I.pool[I.roles[n]];
  const source=role("source").body,audit=role("audit").body;
  const P=Function(I.source_parser.body+";return parseDH16Declaration;")();
  const X=Function(I.lexical.body+";return q14ThreeLexical437;")()();
  const M=JSON.parse(role("operand_map").body),V=JSON.parse(role("creation_inverse").body);
  const L=JSON.parse(role("manual_ledger").body),F=JSON.parse(role("first_complete").body);
  C("bounded-direct-input",Object.keys(I.pool).length===17&&I.inventory.whole_bodies===17,"Seventeen complete direct bodies; no recursive gate execution.");
  for(const [key,w]of Object.entries(I.pool))C("body:"+key,sameId(rid(w),w)&&key===w.record.computed_git_blob,"Whole UTF-8 byte/Git/SHA identity.");
  for(const name of ["source_parser","lexical","utility"])C("utility:"+name,sameId(rid(I[name]),I[name]),"Pinned source utility identity; source helpers only.");
  C("selected-source",I.roles.source==="f2f589fe2b8e850c185d9db70b94561c64c3bc42","Frozen first source.");
  C("selected-audit",I.roles.audit==="0cb97065496734d8690b17f6159d52ace0217286","Frozen full imported audit.");
  C("first-source",F.source.body===source&&sameId(F.source,role("source")),"Complete source retained in FirstComplete.");
  C("first-audit",F.audit.body===audit&&sameId(F.audit,role("audit")),"Complete audit retained in FirstComplete.");
  C("single-public",(source.match(/^theorem /gm)||[]).length===1,"One public original8 endpoint.");
  C("namespace",source.includes("namespace "+I.namespace+"\n")&&source.includes("end "+I.namespace),"Literal mathematical namespace.");
  C("imports",source.startsWith("import P196.Direct196Nongrowth.K3NotNineEarlierHistoryResidual\nimport P196.Direct196Nongrowth.GrowingMatchedOffset\n"),"Only selected parent and offset imports added.");
  C("source-scope",source.includes("SOURCE_ONLY_UNCOMPILED")&&source.includes("No finite-ray or global196 exclusion"),"Source status and narrow scope stay explicit.");
  C("no-proof-placeholder",!/^\s*(?:private\s+)?(?:axiom|unsafe|opaque)\b/m.test(source)&&!/(?:^|\s)(?:sorry|admit|native_decide)(?:\s|$)/m.test(source),"No placeholder or native tactic.");
  const D=P(source,I.endpoint),Old=P(role("parent").body,"global_not_nine_earlier_history");
  C("original8-header",norm(D.header)===norm(Old.header)&&eq(D.args,M.public_arguments),"Original eight binders unchanged.");
  C("whole-parent-result",norm(X.strip(X.split(D.result,"∧")[0]))===norm(Old.result),"Complete original head/earlier-history result remains first.");
  C("mapped-public-type",norm(D.type)===norm(M.literal_public_type),"Operand map retains the exact public type.");
  C("parent-call",D.proof.includes("have hOld := global_not_nine_earlier_history t ell W d e g hCommon hK3\n  refine ⟨hOld,?_⟩"),"Single existing original8 application, whole result retained.");
  C("same-history-intro",D.proof.includes("intro p L hHistory hEleven hcU hcT hcR hGNine hUFour"),"All nine returned inputs refer to one supplied witness.");
  C("source-query",source.includes("#print axioms "+I.endpoint),"Full endpoint query is present but unrun.");
  let an=0;const renamed=audit.replace(/^example\b/gm,()=>("theorem audit_"+an++));
  C("two-full-audits",an===2,"Exactly full8 and full17 imported applications.");
  const A0=P(renamed,"audit_0"),A1=P(renamed,"audit_1");
  C("audit8-type",norm(A0.type)===norm(D.type)&&eq(A0.args,D.args),"Whole public type and eight caller arguments.");
  C("audit8-call",norm(A0.proof)===norm(I.endpoint+" "+D.args.join(" ")),"Direct complete original8 term.");
  C("audit17-args",eq(A1.args,M.public_arguments.concat(M.consequent_arguments))&&A1.args.length===17,"Eight original plus nine consequent binders.");
  const mark="columnSum p L 1=4 →",pos=D.result.indexOf(mark);
  C("audit17-result",pos>=0&&norm(A1.result)===norm(D.result.slice(pos+mark.length)),"All seven resulting coefficient/carry facts remain literal.");
  C("audit17-call",norm(A1.proof)===norm("("+I.endpoint+" "+D.args.join(" ")+").2 "+M.consequent_arguments.join(" ")),"Same witness and exact nine proposition/value operands.");
  C("audit-query",audit.includes("#print axioms "+I.namespace+"."+I.endpoint),"Fully qualified unrun imported axiom query.");
  for(const x of M.literal_helpers){
   const selected=P(source,x.name).declaration,donor=P(role("donor197").body,x.name).declaration;
   C("literal-helper:"+x.name,selected===donor&&selected===x.declaration&&source.indexOf(selected)===x.selected_offset&&role("donor197").body.indexOf(donor)===x.donor_offset,"Whole copied declaration and exact offsets.");
  }
  const outer=M.literal_outer_prefix;
  C("literal-outer-prefix",source.slice(outer.selected_offset,outer.selected_offset+outer.text.length)===outer.text&&role("donor197").body.slice(outer.donor_offset,outer.donor_offset+outer.text.length)===outer.text,"Literal predecessor leading proof prefix reused.");
  C("new-helper-count",M.arithmetic_helpers.length===3&&M.assemblies.length===2,"Three small new implications and two assemblies.");
  for(const h of M.arithmetic_helpers){
   const actual=P(source,h.name);
   C("new-helper:"+h.name,actual.declaration===h.declaration&&L.arithmetic_helpers.some(x=>x.name===h.name&&x.declaration===h.declaration&&x.status==="MANUAL_SOURCE_ASSESSMENT_PASS"),"Whole helper bound to its manual mathematical assessment.");
  }
  C("helper-arity",eq(M.arithmetic_helpers.map(x=>x.Nat_arguments),[5,5,4]),"At most five natural-number variables in each new arithmetic implication.");
  const B=P(source,"incoming_one_four_third_upper");
  const fq="P196.Direct196Nongrowth.GrowingMatchedOffset.physical_matched_growing_offset";
  const call=X.call(B.proof,fq,"\n  have hA1");
  C("offset14-arguments",call.length===14&&call.map(norm).every((x,i)=>x===norm(M.offset_call.full_arguments[i])),"All fourteen fixed same-row offset operands.");
  C("offset-selected",I.roles.offset_source==="915632d984e9d9d1b0cc9ec3d93acb56a58064be"&&I.roles.offset_audit==="b57ccd0e951d94b81f54a3615927a7287d510d2b","Selected admitted-source interface reused; runtime evidence not replayed.");
  C("upper-room",norm(B.header).includes("(hN:3≤N)")&&norm(B.result)==="nextColumnsaN2≤13","Width3 keeps column2 interior.");
  C("offset-phases",B.proof.includes("have hA1 : a 1=3+9*backCarry a N 1 := hMatched.1")&&B.proof.includes("have hLow2 : carry a 2=backCarry a N 1 := hMatched.2"),"Both reflected offset phases are retained.");
  C("upper-two-inlets",B.proof.includes("rw [hA1,hLow2] at hTwo")&&B.proof.includes("rw [hLow2] at hHighTwo")&&B.proof.includes("hBackTwoBound hHighTwo hTwo"),"Same back bit enters both balance and ordinary upper bound.");
  for(const d of M.direct_interfaces){
   const r=d.role==="offset"?"offset_source":d.role;
   C("interface:"+d.name,norm(P(role(r).body,d.name).type)===norm(d.type),"Complete exact direct supplier type.");
  }
  const S=P(source,"scalar_three_nines");
  C("third-data-full-inlets",S.proof.includes("⟨_hx,_hy,_hv,hhn,hkn,hjn,hIn,hYMap,hMid,hVMap,hLast,hWMap⟩"),"All three reflected bits and three maps are from the same ThirdData.");
  C("nine-step-two-calls",(S.proof.match(/scalar_nine_step /g)||[]).length===2&&S.proof.includes("scalar_nine_step x y hn kn hx13 hhn hkn hIn hYMap0 hMid")&&S.proof.includes("scalar_nine_step y v kn jn hY13 hkn hjn hMid hVMap0 hLast"),"Consecutive U/T/R scalar steps with complete inlets.");
  C("final-nine-emission",S.proof.includes("have hW : w=9 := by simpa [hV,hJN] using hWMap"),"Last existing R→Q map specializes to9.");
  C("actual-clock",D.proof.includes("show t-7+1=t-6 by omega")&&D.proof.includes("DecimalWidthGrowth.numeric196_width_bounds (t-7)"),"One-step actual predecessor at the exact time.");
  C("actual-width",D.proof.includes("have ht : 110≤t := hCommon.1")&&D.proof.includes("have hN : 3≤N := by omega"),"Existing global lower time supplies interior room.");
  C("canonical-same-map",D.proof.includes("exact (hRep i (by omega)).symm.trans (hSame i (by omega))"),"Finite active canonical equality; no whole-function equality assumed.");
  C("three-ng-width",D.proof.includes("simp only [iterPairs, nextWidth, hcU, hCT, hCR, if_true]"),"Exactly the original three terminal nongrowth facts collapse the widths.");
  C("support-existing-classification",D.proof.includes("(scalar_support_iff _ _ _ _ _ _ _).mp hSD")&&D.proof.includes("rw [hUFour,hQNine] at hSupport"),"Projects the existing Support theorem; no classification rerun.");
  C("same-third-data",D.proof.includes("third_column_data u L hu (by omega) hcU hcT hcR hQEleven")&&D.proof.includes("rw [hUFour,hT1,hR1,hBU,hBT,hBR] at hThird"),"All third-column parameters specialized from the same row.");
  C("global-output-orientation",D.proof.includes("(hQMap 2 (by omega)).symm.trans hQ2"),"Q2=G2 is used in the correct direction.");
  C("finite-scope-not-claimed",!D.result.includes("False")&&!D.result.includes("∈")&&I.qualification.native==="UNRUN","The prefix theorem is not a G1nine elimination.");
  C("manual-topics",L.topics.length===10&&L.selected_source_changes_after_first_complete===0,"Ten mathematical/interface topics; fixed selected source.");
  let stageCount=0,positionCount=0;
  for(const pair of V.pairs){
   const before=V.pool[pair.before],after=V.pool[pair.after];
   C("inverse-identity:"+pair.id,sameId(rid(before),before)&&sameId(rid(after),after),"Whole before/after bodies.");
   let cur=before.body;
   for(const st of pair.stages){
    stageCount++;const starting=cur;
    for(const span of st.spans){positionCount++;if(cur.slice(span.position,span.position+span.remove.length)!==span.remove)throw Error("inverse remove mismatch");cur=cur.slice(0,span.position)+span.insert+cur.slice(span.position+span.remove.length);}
    C("inverse-forward:"+pair.id,sameId(U.rawIdentity(U.utf8Encode(cur,33554432)),V.pool[st.after]),"Forward source creation reproduces exact selected identity.");
    let back=cur;for(const span of [...st.spans].reverse()){if(back.slice(span.position,span.position+span.insert.length)!==span.insert)throw Error("inverse insert mismatch");back=back.slice(0,span.position)+span.remove+back.slice(span.position+span.insert.length);}
    C("inverse-reverse:"+pair.id,back===starting,"Reverse restores the whole original empty body.");
   }
   C("creation-absence:"+pair.id,before.body===""&&!pair.before_exists&&pair.after_exists&&pair.inverse.restore_absence===true&&cur===after.body,"Additive creation retains original absence.");
  }
  C("creation-counts",V.pairs.length===2&&stageCount===2&&positionCount===2&&Object.keys(V.pool).length===3,"Exact2 pairs/2 stages/2 positions/3 bodies.");
  C("no-runtime-actions",I.actions.lean===0&&I.actions.native===0&&I.actions.ancestor_replay===0&&I.actions.finite_enumeration===0,"This input records source-only work.");
  return {schema:"p196-root179-437-g1-nine-first-family-source-checks-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL_SOURCE_ONLY",source:role("source").record,audit:role("audit").record,checks,check_count:checks.length,pass_count:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),lean_invocations:0,native_invocations:0,ancestor_replays:0,finite_enumerations:0};
 }catch(e){return {schema:"p196-root179-437-g1-nine-first-family-source-checks-v1",status:"ERROR_SOURCE_ONLY",checks,check_count:checks.length,pass_count:checks.filter(x=>x.pass).length,error:String(e),lean_invocations:0,native_invocations:0,ancestor_replays:0,finite_enumerations:0};}
}
