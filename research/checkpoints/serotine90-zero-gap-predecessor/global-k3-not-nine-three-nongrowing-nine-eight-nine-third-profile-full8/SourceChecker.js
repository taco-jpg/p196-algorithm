function compareNineEightThirdSource437(I,U,P){
 const checks=[]; const check=(id,ok,detail)=>checks.push({id,pass:!!ok,detail:detail??null});
 const norm=s=>s.replace(/\s+/g,"");
 const id=w=>U.rawIdentity(U.utf8Encode(w.body,33554432));
 const eq=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const get=role=>I.pool[I.roles[role]];
 try{
  check("schema",I.schema==="p196.original8.nine_eight_g2nine.third_profile.complete_source_input.v1");
  check("source-pin",I.roles.source==="5b4ec63afccedba9cb3185adc95668b800f04772");
  check("audit-pin",I.roles.audit==="01f0683bb11bf7a7e806b6355ecade28025b079f");
  check("whole-body-count",Object.keys(I.pool).length===34);
  for(const[pin,w]of Object.entries(I.pool))check("whole:"+pin,eq(id(w),w.record)&&pin===w.record.computed_git_blob);
  for(const[role,pin]of Object.entries(I.roles))check("role:"+role,!!I.pool[pin]&&I.pool[pin].record.computed_git_blob===pin);
  const S=get("source").body,A=get("audit").body,M=JSON.parse(get("operand_map").body),
    L=JSON.parse(get("manual_ledger").body),V=JSON.parse(get("creation_inverse").body),
    C=JSON.parse(get("donor_copies").body),H=JSON.parse(get("source_successor_history").body);
  const D=P(S,I.endpoint),PD=P(get("parent_source").body,"global_not_nine_three_nongrowing_nine_eight_correlated_profile");
  let n=0;const AS=A.replace(/^example\b/gm,()=>"theorem full_audit_"+n++);
  const A0=P(AS,"full_audit_0"),A1=P(AS,"full_audit_1");
  check("one-public-endpoint",[...S.matchAll(/^theorem /gm)].length===1);
  check("original8-header-literal",D.header===PD.header&&D.args.length===8);
  check("whole-parent-result-literal",D.result.startsWith("("+PD.result+") ∧"));
  check("parent-call-once",D.proof.split("global_not_nine_three_nongrowing_nine_eight_correlated_profile").length-1===1);
  check("public-solver-zero",!/\b(?:omega|decide|simp|simp_all|aesop|native_decide)\b/.test(D.proof));
  check("full-audits-count",n===2);
  check("audit-full8-type",norm(A0.type)===norm(D.type)&&A0.args.length===8);
  check("audit-full18-type",norm(A1.result)===norm(M.selected_payload)&&A1.args.length===18);
  check("audit-original8-prefix",JSON.stringify(A1.args.slice(0,8))===JSON.stringify(M.original_arguments));
  check("audit-returned10-order",JSON.stringify(A1.args.slice(8))===JSON.stringify(M.returned_arguments));
  check("audit-full8-call",norm(A0.proof)==="byexact"+I.endpoint+"tellWdeghCommonhK3");
  check("audit-full18-call",norm(A1.proof)==="byexact("+I.endpoint+"tellWdeghCommonhK3).2pLhHistoryhElevenhcUhcThcRhGNinehUEighthGTwo");
  check("public-result-map",D.result===M.new_public_result);
  check("full-query-source",S.includes("#print axioms "+I.endpoint));
  check("full-query-audit",A.includes("#print axioms "+M.full_public_name));
  check("same-new-payload",norm(D.result).endsWith(norm(M.selected_payload)));
  const Q=P(S,"actual_third_profile");
  const parentPayload=PD.result.slice(PD.result.indexOf("let u := columnSum p L"));
  check("private-parent-payload-complete",norm(Q.header).includes(norm("(hData : "+parentPayload+")")));
  check("private-actual8-supplies-k3",norm(D.proof).includes("actual_third_profiletellWdegpLhK3hHistoryhcUhcThcRhElevenhGNinehGTwo"));
  check("same-parent-witness-obtained",Q.proof.includes("a,N,ha,hWidthGrow,hGrow,hActualMap,hA1,hALow2,hA2,hALow3"));
  check("no-new-canonical-predecessor",!Q.proof.includes("numeric196_width_bounds")&&!Q.proof.includes("representation_next"));
  check("same-t7-time",Q.proof.includes("canonical_admissible (orbit 196 (t-7)) a N ha"));
  check("same-width",Q.proof.includes("have hN : 5≤N := by omega")&&Q.proof.includes("have hWidthZero : (iterPairs U L 3).1=L"));
  check("bounded-q-map",Q.proof.includes("have hQMap : ∀ m, m<L → Q U L m=G m"));
  check("selected-current9ports",Q.proof.includes("⟨hU13,_hT6,_hR14,hULow3,hTLow3,hRLow3,hB0,hB1,hB2⟩"));
  check("actual-E3-exclusions",Q.proof.includes("have hExcluded : E 3≠3 ∧ E 3≠8")&&Q.proof.includes("hProfile.three (by rfl) 3"));
  check("original-E-width",Q.proof.includes("hFull.previous.original.entry.incoming_width"));
  check("no-new-returned-guard",!M.selected_payload.includes("DoubleLowGuard"));
  check("same-map-including-zero",Q.proof.includes("∀ m, m<N+1 → nextColumns A N m=U m"));
  check("source-Nat-find-zero",!/\bNat\.find/.test(S));
  const code=S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  check("no-proof-placeholder",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(code));
  check("manual-source-pin",eq(L.selected_source,get("source").record));
  check("manual-audit-pin",eq(L.selected_audit,get("audit").record));
  check("manual-topics18",L.topics.length===18);
  check("manual-scalars21",L.scalar_assessments.length===21);
  check("new-scalar-names21",M.new_scalar_names.length===21);
  let maxNat=0;
  for(const name of M.new_scalar_names){
    const d=P(S,name);const first=/^\(([^:]+):\s*Nat\)/.exec(d.header);
    const count=first?first[1].trim().split(/\s+/).length:Infinity;maxNat=Math.max(maxNat,count);
    check("scalar-bounded:"+name,count<=5&&count>=1);
    check("scalar-manual:"+name,L.scalar_assessments.some(x=>x.name===name&&x.assessment.length>0));
  }
  check("new-scalar-max5",maxNat===5);
  check("literal-copies8",C.copies.length===8);
  for(const c of C.copies){
    const dw=I.pool[c.donor.computed_git_blob];
    check("copy:"+c.name,!!dw&&P(dw.body,c.name).declaration===c.declaration&&P(S,c.name).declaration===c.declaration);
  }
  const R=P(S,"incoming_five_reflected_one"),IP=P(S,"incoming_third_phases");
  const ray=P(get("zero_ray").body,"growing_matched_nine_zero_ray_impossible");
  let ra=0;const rAudit=get("zero_ray_audit").body.replace(/^example\b/gm,()=>"theorem ray_audit_"+ra++);
  check("ray-full14-interface",ray.args.length===14&&P(rAudit,"ray_audit_0").args.length===14);
  check("ray-audit-type",norm(ray.type)===norm(P(rAudit,"ray_audit_0").type));
  check("ray-scope-admission",get("zero_ray_admission").body.includes("ROOT_SCOPED_NATIVE_PREFIX_ADMITTED_SEVEN_FULL_ENDPOINTS")&&get("zero_ray_admission").body.includes(I.roles.zero_ray));
  check("ray-once",S.split("growing_matched_nine_zero_ray_impossible").length-1===1);
  check("ray-exact14-operands",norm(R.proof).includes("AU N4hAhU".replace(/\s/g,"")+"(byomega)hGrowhMaphANinehUNinehLow4hBack4hZero"));
  check("ray-whole-map-domain",norm(R.header).includes("∀m,m<N+1→nextColumnsANm=Um"));
  check("ray-index4-room",R.header.includes("(hN : 5≤N)")&&R.proof.includes("growing_balance A N 4"));
  check("ray-local-nines",R.proof.includes("obtain ⟨hUNine,hANine⟩ := scalar_ray_pair"));
  check("ray-incoming-low-reflected",norm(R.header).includes("hLow4:carryA4=1")&&norm(R.header).includes("hBack4:backCarryAN4=0"));
  check("offset-once",S.split("physical_matched_growing_offset").length-1===1);
  check("offset-positive3",norm(IP.proof).includes("AN363(backCarryAN2)hA"));
  check("offset-whole14-map",M.calls.find(x=>x.role==="positive matched offset").arguments.length===14);
  check("direct-five-scalar",IP.proof.includes("scalar_incoming_five"));
  check("direct-six-scalar",IP.proof.includes("scalar_incoming_six"));
  check("six-zero-free-bits",norm(M.selected_payload).includes("(A3=0∧carryA4=0∧backCarryAN3=0)"));
  check("six-high-all-ones",norm(M.selected_payload).includes("A2=15∧A3=9∧carryA3=1∧carryA4=1∧backCarryAN3=1∧backCarryAN4=1"));
  check("five-ray-port",norm(M.selected_payload).includes("(U3=5→h=1)"));
  check("U-values-569",norm(M.selected_payload).includes("(U3=5∨U3=6∨U3=9)"));
  check("guard-filter-no12-no17",norm(M.selected_payload).includes("(G3≠12∧G3≠17)"));
  check("first-group-tail",norm(M.profiles.groups).includes("z=9+2*k+j∧h=1∧k+j≤1"));
  check("third-group-eighteen",norm(M.profiles.groups).includes("x=6∧y=14∧r=8∧z=18∧h=1∧k=0∧j=1"));
  check("G3-eighteen-not-excluded",!norm(M.selected_payload).includes("G3≠18"));
  check("five-groups",M.profiles.groups.split(" ∨").length===5);
  check("three-Gnine-rows",M.profiles.nine_rows.split(" ∨").length===3);
  for(const [x,y,r,lu,lt,lr,h,k,j]of [[5,12,4,0,1,0,1,0,0],[6,14,9,0,1,1,1,1,0],[9,9,9,1,0,1,0,1,0]]){
   const expected="U3="+x+"∧TUL3="+y+"∧RUL3="+r+"∧carryU4="+lu+"∧carry(TUL)4="+lt+"∧carry(RUL)4="+lr+"∧h="+h+"∧k="+k+"∧j="+j;
   check("Gnine-carries:"+x+"/"+y+"/"+r,norm(M.profiles.nine_rows).includes(expected));
  }
  const GF=P(S,"third_nine_guard_filter");
  check("G2-reflected-join",GF.proof.includes("hBack2Eq.trans (scalar_nine_bit"));
  check("G3-current-low1",GF.proof.includes("have hLow3 : carry G 3=1"));
  check("G3-growing-balance",GF.proof.includes("growing_balance G W 3"));
  check("E3-only-exclusions",GF.header.includes("(hExcluded : E 3≠3 ∧ E 3≠8)"));
  check("G3-balance-definitional",GF.proof.includes("exact hRaw"));
  let stages=0,positions=0;
  for(const [pin,w]of Object.entries(V.complete_bodies))check("inverse-whole:"+pin,eq(id(w),w.record)&&pin===w.record.computed_git_blob);
  for(const pair of V.pairs){
    let current=V.complete_bodies[pair.before.computed_git_blob].body;
    for(const st of pair.stages){
      stages++;positions+=st.positions.length;
      check("inverse-before:"+pair.role+":"+st.ordinal,eq(id({body:current}),st.before));
      let next=current;
      for(const p of [...st.positions].sort((a,b)=>b.before_char_start-a.before_char_start)){
        check("inverse-old-span:"+pair.role+":"+st.ordinal,current.slice(p.before_char_start,p.before_char_end)===p.old_text);
        next=next.slice(0,p.before_char_start)+p.new_text+next.slice(p.before_char_end);
      }
      check("inverse-forward:"+pair.role+":"+st.ordinal,eq(id({body:next}),st.after)&&next===V.complete_bodies[st.after.computed_git_blob].body);
      let back=next;
      for(const p of [...st.positions].sort((a,b)=>b.after_char_start-a.after_char_start)){
        check("inverse-new-span:"+pair.role+":"+st.ordinal,next.slice(p.after_char_start,p.after_char_end)===p.new_text);
        back=back.slice(0,p.after_char_start)+p.old_text+back.slice(p.after_char_end);
      }
      check("inverse-reverse:"+pair.role+":"+st.ordinal,back===current);
      current=next;
    }
    check("inverse-final:"+pair.role,eq(id({body:current}),pair.after)&&pair.after.computed_git_blob===I.roles[pair.role]);
  }
  check("inverse-counts-2-5-5-6",V.pairs.length===2&&stages===5&&positions===5&&Object.keys(V.complete_bodies).length===6);
  check("first-source-preserved",H.before.source.record.computed_git_blob==="6d22e8115bd5db73fdb99d4745621d3f7f16a83c");
  check("first-audit-preserved",H.before.audit.record.computed_git_blob==="3ae5a2324f0b7ee69c1385592fe116e0266aaa22");
  check("successor-selected",eq(H.after.source.record,get("source").record)&&eq(H.after.audit.record,get("audit").record));
  check("late-parent-closure",get("parent_peer_review").body.includes(I.roles.parent_source)&&get("parent_peer_index").body.includes(I.roles.parent_peer_review));
  check("first-pending-preserved",JSON.parse(get("first_complete").body).parent_status_at_creation.includes("in progress"));
  check("execution-zero-before",Object.values(I.execution_before).every(v=>v===0));
  return{status:checks.every(c=>c.pass)?"PASS_SOURCE_ONLY_UNCOMPILED":"FAIL_SOURCE_ONLY",check_count:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),checks,native_invocations:0,finite_search_invocations:0,ancestor_gate_replays:0,qualification:"Direct whole-byte, interface, construction and recorded-manual-source observations. No Lean/kernel acceptance is claimed."};
 }catch(e){return{status:"ERROR_SOURCE_ONLY",error:String(e),check_count:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),checks,native_invocations:0,qualification:"All returned prefix observations retained; no whole retry is authorized by this output."};}
}
