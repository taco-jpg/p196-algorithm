function compareG1NineGuardedDepartureSource437(I,U){
 const checks=[];const norm=s=>s.replace(/\\s+/g,"");
 const row=(name,ok,detail=null)=>checks.push({name,pass:!!ok,detail});
 const same=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const byRole=r=>{const w=I.pool[I.roles[r]];if(!w)throw Error("missing role "+r);return w;};
 const parsed=r=>JSON.parse(byRole(r).body);
 for(const [pin,w]of Object.entries(I.pool)){
  const id=U.rawIdentity(U.utf8Encode(w.body,33554432));
  row("whole_body:"+pin,pin===id.computed_git_blob&&same(id,w.record),{bytes:id.bytes});
 }
 row("pool_inventory",I.inventory.whole_bodies===Object.keys(I.pool).length);
 for(const [r,pin]of Object.entries(I.roles))row("role:"+r,!!I.pool[pin]);
 const P=Function(byRole("source_parser").body+";return parseDH16Declaration;")();
 const S=byRole("source").body,A=byRole("audit").body,B=byRole("parent_source").body;
 const selected=P(S,I.endpoint),parent=P(B,"global_not_nine_three_nongrowing_nine_four_matched_exit");
 row("selected_source",same(I.selected.source,byRole("source").record));
 row("selected_audit",same(I.selected.audit,byRole("audit").record));
 row("original8_header",norm(selected.header)===norm(parent.header)&&selected.args.length===8);
 row("whole_parent_result_first",norm(selected.result).startsWith("("+norm(parent.result)+")∧"));
 row("single_parent_application",(selected.proof.match(/global_not_nine_three_nongrowing_nine_four_matched_exit/g)||[]).length===1);
 row("same_parent_operands",norm(selected.proof).includes("global_not_nine_three_nongrowing_nine_four_matched_exittellWdeghCommonhK3"));
 row("same_incoming_witness",norm(selected.proof).includes("a,N,ha,hNL,hAG,hAU,j,⟨hProfileSaved,hMatched⟩"));
 row("same_returned_inlets",norm(selected.proof).includes("hOld.2pLhHistoryhElevenhcUhcThcRhGNinehUFour"));
 row("original_guard_projection",selected.proof.includes("hp.three (by rfl)")&&selected.proof.includes("ell-1-k=ell-(k+1)"));
 row("original_earlier_high",selected.proof.includes("hp.earlier_high 0 (by decide)"));
 row("literal_width_projection",selected.proof.includes("change (iterPairs u L 3).1=W at hWidthHistory"));
 row("no_extra_caller",selected.args.join(",")===parent.args.join(","));
 const ledger=parsed("manual_ledger"),map=parsed("operand_map"),first=parsed("first_complete"),inv=parsed("creation_inverse");
 row("map_exact_header_result",norm(map.header)===norm(selected.header)&&norm(map.result)===norm(selected.result));
 row("map_counts",map.public_argument_count===8&&map.complete_audit_arguments.join(",")==="8,17");
 row("first_complete_exact",same(first.source.record,byRole("source").record)&&same(first.audit.record,byRole("audit").record));
 row("first_complete_prior_gate0",first.prepublication_history.source_comparison_invocations===0&&first.prepublication_history.native_invocations===0);
 const copies=["growing_balance","reflected_eq","nongrowing_eq"];
 for(const n of copies)row("literal_private:"+n,P(S,n).declaration===P(B,n).declaration);
 row("private_copy_count",ledger.literal_private_copies.join(",")===copies.join(","));
 for(const h of ledger.new_scalar_helpers){
  const d=P(S,h.name);
  const nats=[...d.header.matchAll(/\\(([^():]+):\\s*Nat\\s*\\)/g)].reduce((n,m)=>n+m[1].trim().split(/\\s+/).length,0);
  row("scalar_source:"+h.name,nats>=1&&nats<=4&&d.proof.includes("omega")&&typeof h.assessment==="string"&&h.assessment.length>0,{nat_parameters:nats});
 }
 row("new_helper_count",ledger.new_scalar_helpers.length===13&&ledger.maximum_nat_parameters===4);
 row("manual_topics",ledger.manual_topics.length===16&&ledger.manual_topics.every(x=>typeof x.assessment==="string"&&x.assessment.length>0));
 row("single_new_G_induction",(S.match(/induction k using Nat\\.strongRecOn/g)||[]).length===1);
 row("existing_zero_trace_API",P(S,"zero_carries_of_small_prefix").proof.includes("forward_trace_unique"));
 row("held_zero_trace_API",byRole("foundation").body.includes("theorem forward_trace_unique"));
 row("least_G_departure",P(S,"first_guarded_departure").proof.includes("Nat.find hExists")&&P(S,"first_guarded_departure").proof.includes("Nat.find_min'"));
 row("half_width_from_high",P(S,"first_guarded_departure").proof.includes("obtain ⟨k,hk,hHighK⟩ := hHigh")&&P(S,"first_guarded_departure").proof.includes("hE.2.2.2.1 k hk"));
 row("U_room_reuses_symmetry",P(S,"exit_symmetry_room").proof.includes("hu.2.2.2.1 j"));
 row("current_next_reflection_distinct",norm(selected.result).includes("backCarry(columnSumgW)Wq=0")&&norm(selected.result).includes("backCarry(columnSumeell)ell(q+1)"));
 row("zero_branch_exact_values",map.reflected_zero_values.join(",")==="4,5,6,7");
 row("one_branch_exact_values",map.reflected_one_values.join(",")==="10,11,13,14,15,16,18");
 row("G18_retained",norm(selected.result).includes("columnSumgWq=18"));
 row("V_current_lower_used",P(S,"first_guarded_departure").proof.includes("scalar_reflected_one_lower"));
 row("same_E_V_map",P(S,"first_guarded_departure").proof.includes("nongrowing_eq E (W+1) q hE"));
 let serial=0;const renamed=A.replace(/^example /gm,()=> "theorem audit_"+serial+++" ");
 row("two_full_audits",serial===2);
 const a0=P(renamed,"audit_0"),a1=P(renamed,"audit_1");
 row("audit_original8",a0.args.length===8&&norm(a0.header)===norm(selected.header)&&norm(a0.result)===norm(selected.result));
 const second=selected.result.slice(selected.result.lastIndexOf("∀ (p"));
 const wanted=second.slice(second.indexOf("∃ (a"));
 row("audit_conditional17",a1.args.length===17&&norm(a1.result)===norm(wanted));
 row("audit_original_call",norm(a0.proof)==="byexact"+I.namespace+"."+I.endpoint+"tellWdeghCommonhK3");
 row("audit_conditional_call",norm(a1.proof)==="byexact("+I.namespace+"."+I.endpoint+"tellWdeghCommonhK3).2pLhHistoryhElevenhcUhcThcRhGNinehUFour");
 row("full_axiom_query",A.includes("#print axioms "+I.namespace+"."+I.endpoint));
 row("no_admitted_code",!/^\\s*(?:axiom|sorry|admit)\\b/m.test(S)&&! /\\b(?:native_decide|run_tac)\\b/.test(S));
 let stages=0,positions=0;const inversePins=new Set();
 for(const [pin,w]of Object.entries(inv.bodies)){
  row("inverse_body:"+pin,same(U.rawIdentity(U.utf8Encode(w.body,33554432)),w.record)&&pin===w.record.computed_git_blob);inversePins.add(pin);
 }
 for(const pair of inv.pairs){
  let now=inv.bodies[pair.before.computed_git_blob].body;
  for(const stage of pair.stages){
   stages++;row("stage_before:"+stages,same(U.rawIdentity(U.utf8Encode(now,33554432)),stage.before));
   for(const span of stage.spans){positions++;row("span_exact:"+positions,now.slice(span.offset,span.offset+span.before.length)===span.before);now=now.slice(0,span.offset)+span.after+now.slice(span.offset+span.before.length);}
   row("stage_after:"+stages,same(U.rawIdentity(U.utf8Encode(now,33554432)),stage.after));
  }
  row("pair_after:"+pair.path,same(U.rawIdentity(U.utf8Encode(now,33554432)),pair.after));
  let back=now;
  for(const stage of [...pair.stages].reverse()){
   for(const span of [...stage.spans].reverse()){
    row("reverse_span:"+pair.path+":"+span.offset,back.slice(span.offset,span.offset+span.after.length)===span.after);
    back=back.slice(0,span.offset)+span.before+back.slice(span.offset+span.after.length);
   }
  }
  row("pair_reverse:"+pair.path,same(U.rawIdentity(U.utf8Encode(back,33554432)),pair.before));
 }
 row("complete_creation_counts",inv.pairs.length===2&&stages===3&&positions===3&&inversePins.size===4&&inv.counts.pairs===2&&inv.counts.stages===3&&inv.counts.positions===3);
 const peer=parsed("parent_peer_review");
 row("closed_parent_exact",same(peer.selected.source,byRole("parent_source").record)&&same(peer.selected.audit,byRole("parent_audit").record)&&peer.status==="PASS_BOUNDED_SOURCE_API_REVIEW_NATIVE_UNRUN");
 row("source_only_actions",Object.values(I.actions).every(n=>n===0)&&I.qualification.native_status==="UNRUN");
 row("scope_qualification",I.qualification.G18_retained&&I.qualification.next16_14_9_9_retained&&I.qualification.no_original196_closure);
 return{schema:"p196-g1-nine-guarded-departure-source-checks-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_NATIVE_UNRUN":"FAIL_SOURCE_OBSERVATION",checks,check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),selected:I.selected,manual_assessment_record:byRole("manual_ledger").record,qualification:"Source identities and interfaces only; no Lean compilation or mathematical solver execution.",actions:{source_comparison:1,native:0,finite_enumeration:0,ancestor_gate_replay:0}};
}
