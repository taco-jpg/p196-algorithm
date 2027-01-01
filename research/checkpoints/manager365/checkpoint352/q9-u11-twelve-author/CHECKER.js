function check(input,manifest){
  const {H,P}=Function(input.helper)();
  const prefix=input.parser_carrier.slice(0,input.parser_carrier.indexOf("\nfunction "))+"\n";
  const {P:AP,A}=Function(prefix+";return {P,A};")();
  const records=[],put=(id,pass)=>records.push({id,pass:pass===true}),eq=(id,a,b)=>put(id,JSON.stringify(a)===JSON.stringify(b));
  const norm=x=>P.scanLean(x).replace(/\s+/g," ").trim(),parse=k=>JSON.parse(input[k]);
  const ident=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}),byPin={};
  for(const row of manifest.inputs){
    const body=input[row.key];put("input."+row.key+".present",typeof body==="string");
    if(typeof body!=="string")continue;const observed=H.ident(body);
    for(const f of ["bytes","sha256","git_blob"])eq("input."+row.key+"."+f,observed[f],row.identity[f]);
    byPin[observed.git_blob]=body;
  }
  const source=input.source,sourceId=H.ident(source),api=parse("api"),inverse=parse("inverse"),supply=parse("supply");
  const equations=parse("equations"),topics=parse("topics"),history=parse("history"),parentApi=parse("parent_api");
  eq("selected.source",api.selected.source,sourceId);eq("selected.public",api.selected.public_audit,H.ident(input.public));
  eq("selected.full",api.selected.full_audit,H.ident(input.full));eq("manifest.selected",manifest.selected_source,sourceId);
  const names=[...P.scanLean(source).matchAll(/^(?:private )?(?:noncomputable )?(?:def|theorem|abbrev|lemma)\s+([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
  eq("own.names",names,api.own_declarations.map(x=>x.name));eq("own.count",names.length,7);
  for(const d of api.own_declarations){
    const actual=P.apiDecl(source,d.name,sourceId.git_blob);
    for(const f of ["qualified","kind","header","binders","type","args","body","declaration"])eq("own."+d.name+"."+f,actual[f],d[f]);
  }
  eq("private.literal_count",api.literal_private_copies.length,3);
  for(const copy of api.literal_private_copies){
    const owner=byPin[copy.owner.git_blob];put("copy."+copy.name+".owner",typeof owner==="string");
    if(typeof owner!=="string")continue;
    eq("copy."+copy.name+".owner_identity",H.ident(owner),copy.owner);
    const donor=P.apiDecl(owner,copy.name,copy.owner.git_blob),selected=P.apiDecl(source,copy.name,sourceId.git_blob);
    eq("copy."+copy.name+".exact",selected.declaration,donor.declaration);
    eq("copy."+copy.name+".record",copy.declaration,donor.declaration);
    eq("copy."+copy.name+".identity",H.ident(copy.declaration),copy.identity);
  }
  const inv=inverse.source;let forward=inv.template;
  for(const copy of inv.copies){
    eq("inverse.token."+copy.name,forward.split(copy.placeholder).length-1,1);
    eq("inverse.copy_api."+copy.name,copy.declaration,api.literal_private_copies.find(x=>x.name===copy.name)?.declaration);
    forward=forward.replace(copy.placeholder,()=>copy.declaration);
  }
  const parentType=inv.parent_type;
  eq("inverse.parent_owner",parentType.owner,H.ident(input.parent_source));
  eq("inverse.parent_type",parentType.body,P.apiDecl(input.parent_source,parentType.name,parentType.owner.git_blob).type);
  eq("inverse.parent_token",forward.split(parentType.placeholder).length-1,1);
  forward=forward.replace(parentType.placeholder,()=>parentType.body);eq("inverse.forward",forward,source);
  let reverse=source;
  for(const copy of inv.copies){
    eq("inverse.copy_body."+copy.name,reverse.split(copy.declaration).length-1,1);
    reverse=reverse.replace(copy.declaration,()=>copy.placeholder);
  }
  eq("inverse.parent_body",reverse.split(parentType.body).length-1,1);
  reverse=reverse.replace(parentType.body,()=>parentType.placeholder);eq("inverse.reverse",reverse,inv.template);
  eq("inverse.selected",inv.selected,sourceId);eq("inverse.base",inv.base,"NEW_ADDITIVE_MODULE");
  eq("inverse.prior_mutations",inverse.prior_source_mutations,0);eq("inverse.native",inverse.native,false);
  const gen=Function("return "+input.generator)()({helper:input.helper,parser_carrier:input.parser_carrier,source,parent_full:input.parent_full});
  eq("audit.public_regenerated",gen.publicBody,input.public);eq("audit.full_regenerated",gen.fullBody,input.full);
  eq("audit.public_counts",gen.public_counts,{assertions:3,arguments:48,complete_body_assertions:2,terminal_exact_rfl_subset:2});
  eq("audit.full_counts",gen.full_counts,{assertions:454,arguments:4549,complete_body_assertions:263,terminal_exact_rfl_subset:257});
  eq("audit.api_public_counts",api.counts.public,gen.public_counts);eq("audit.api_full_counts",api.counts.full,gen.full_counts);
  eq("audit.inverse_generator",inverse.audits.generator,H.ident(input.generator));
  eq("audit.inverse_parent",inverse.audits.parent_full,H.ident(input.parent_full));
  eq("audit.inverse_section",inverse.audits.own_section,H.ident(gen.section));
  eq("audit.inverse_parent_count",inverse.audits.literal_parent_assertions,451);eq("audit.inverse_added_count",inverse.audits.added_assertions,3);
  const inherited=A(input.parent_full,AP),own=A(input.public,AP),all=A(input.full,AP),expected=[...inherited,...own];
  eq("audit.inherited_count",inherited.length,451);eq("audit.own_count",own.length,3);eq("audit.total",all.length,454);
  for(let n=0;n<expected.length;n++)for(const f of["query","block","binders","type","proof","args"])eq("audit.literal."+n+"."+f,all[n][f],expected[n][f]);
  const fullMap=new Map(all.map(x=>[x.query,x]));eq("audit.unique",fullMap.size,all.length);
  eq("contracts.count",api.supplied_and_used_contracts.length,102);
  eq("contracts.parent_literal",api.supplied_and_used_contracts.slice(0,98),parentApi.supplied_and_used_contracts);
  for(const d of api.supplied_and_used_contracts){
    const owner=byPin[d.owner];put("contract."+d.qualified+".owner",typeof owner==="string");if(typeof owner!=="string")continue;
    const actual=P.apiDecl(owner,d.name,d.owner);
    for(const f of["header","binders","type","body","args","declaration","qualified"])eq("contract."+d.qualified+"."+f,actual[f],d[f]);
    const found=fullMap.get(actual.qualified);put("contract."+d.qualified+".audit",!!found);if(!found)continue;
    if(d.qualified==="DecimalDigits.carry"){
      eq("carry.recursive_declaration",norm(d.declaration),"def carry (q : Nat → Nat) : Nat → Nat | 0 => 0 | i + 1 => (q i + carry q i) / 10");
      eq("carry.binders",norm(found.binders),"(q : Nat → Nat)");
      eq("carry.complete_body",norm(found.type),"DecimalDigits.carry q = (fun n => match n with | 0 => 0 | i + 1 => (q i + DecimalDigits.carry q i) / 10)");
      eq("carry.proof",norm(found.proof),"funext n cases n <;> rfl");
    }else{
      const expression=A(P.publicExample(actual)+"\n\n#print axioms "+actual.qualified,AP)[0];
      for(const f of["binders","type","proof"])eq("contract."+d.qualified+".audit_"+f,norm(found[f]),norm(expression[f]));
    }
  }
  const parent=P.apiDecl(input.parent_source,"high_nine_u11_earlier_q_one_from_older_history",H.ident(input.parent_source).git_blob);
  const endpoint=P.apiDecl(source,"high_nine_u11_twelve_from_older_history",sourceId.git_blob);
  const data=P.apiDecl(source,"HighNineU11TwelveData",sourceId.git_blob);
  const profile=P.apiDecl(source,"HighNineU11TwelveAt",sourceId.git_blob);
  const actual=P.apiDecl(source,"actual_u11_twelve_chronology",sourceId.git_blob);
  const exactInputs=["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"];
  eq("original17.names",endpoint.args,exactInputs);eq("original17.parent_names",parent.args,exactInputs);
  eq("original17.binders",endpoint.binders,parent.binders);eq("original17.same_type_first",endpoint.type.slice(0,parent.type.length+4),"("+parent.type+") ∧");
  eq("original17.api_parent",api.original17.parent_declaration,parent);eq("original17.api_child",api.original17.child_declaration,endpoint);
  for(const f of["new_exit","new_count","new_entry"])eq("original17."+f,api.original17[f],false);
  eq("original17.new_caller_premises",api.original17.new_caller_premises,0);
  eq("data.arity",data.arity,19);eq("profile.arity",profile.arity,12);eq("endpoint.arity",endpoint.arity,17);eq("actual.arity",actual.arity,29);
  put("data.whole_parent_first",norm(data.body).startsWith("HighNineU11EarlierQOneData L W P J a r u v q h p g b c e f i s count ∧"));
  put("data.guard_order",norm(data.body).includes("u s = 11 → carry r (s + 1) = 0 → carry r s = 0 → q (s - 5) = 12 →"));
  put("data.same_count_i",norm(data.body).includes("count = 1 ∧ 7 ≤ i ∧ HighNineU11TwelveAt L W P a r u v q h p g s"));
  put("endpoint.parent_called_once",endpoint.body.split("high_nine_u11_earlier_q_one_from_older_history").length===2);
  for(const [id,span]of[
    ["same_original_input","L W P J a r u v q h p g b c e f old"],
    ["retained_first","refine ⟨retained, ?_⟩"],
    ["same_quantifiers","intro k positiveK before i highExit count positive bounded walk nine"],
    ["same_record","retained.2 k positiveK before i highExit count positive bounded walk nine"],
    ["same_result","refine ⟨sameExit, data, ?_⟩"],
    ["guard","intro eleven sigmaZero rhoZero qTwelve"],
    ["bound_from_parent","obtain ⟨countOne, iSeven, earlierHP⟩ := data.2 eleven sigmaZero rhoZero"],
    ["profile_from_parent","obtain ⟨_sameCount, profile⟩ := data.1.2 eleven sigmaZero rhoZero"],
    ["same_physical_call","(i + 2 * count) i k count old before iSeven countOne rfl sameExit profile earlierHP qTwelve"]
  ])put("endpoint."+id,norm(endpoint.body).includes(norm(span)));
  const body=actual.body,has=span=>norm(body).includes(norm(span)),before=(a,b)=>body.indexOf(a)>=0&&body.indexOf(b)>body.indexOf(a);
  for(const [id,span]of[
    ["saved_profile","have savedProfile := profile"],["saved_hp","have savedHP := earlierHP"],
    ["original_system","rcases old.1.1.1 with"],["internal_s9","have sNine : 9 ≤ s := by omega"],
    ["original_before_n","have atN := before (i - 6) (by omega)"],["original_before_d","have atD := before (i - 7) (by omega)"],
    ["same_before_n_index","have beforeN : 3 + (i - 6) = s - 5 := by omega"],["same_before_d_index","have beforeD : 3 + (i - 7) = s - 6 := by omega"],
    ["ng_u_n","actual_ng_cell W u (s - 5) au endU (by omega)"],["ng_v_n","actual_ng_cell W v (s - 5) av endV (by omega)"],
    ["ng_r_n","actual_ng_cell W r (s - 5) ar endR (by omega)"],["growing_a_n","actual_growing_eq L a (s - 5) aa endA (by omega) (by omega)"],
    ["growing_a_d","actual_growing_eq L a (s - 6) aa endA (by omega) (by omega)"],
    ["a_d_actual_quotients","folded_carry_transition a L (s - 6) (by omega) aa.2.2.2.1"],
    ["a_e_actual_quotients","folded_carry_transition a L (s - 7) (by omega) aa.2.2.2.1"],
    ["actual_a_n_relation","aEarlier.1, aEarlier.2"],["actual_a_d_relation","aDPorts.1, aDPorts.2"],
    ["q_n_actual","actual_growing_eq W q (s - 5) aq endQ (by omega) (by omega)"],
    ["q_d_actual","actual_growing_eq W q (s - 6) aq endQ (by omega) (by omega)"],
    ["q_d_quotients","folded_carry_transition q W (s - 6) (by omega) aq.2.2.2.1"],
    ["q_e_quotients","folded_carry_transition q W (s - 7) (by omega) aq.2.2.2.1"],
    ["ng_u_d","actual_ng_cell W u (s - 6) au endU (by omega)"],["ng_v_d","actual_ng_cell W v (s - 6) av endV (by omega)"],
    ["ng_r_d","actual_ng_cell W r (s - 6) ar endR (by omega)"],
    ["ng_h_n","actual_ng_cell P h (s - 5) ah endH (by omega)"],["ng_p_n","actual_ng_cell P p (s - 5) ap endP (by omega)"],
    ["ng_h_d","actual_ng_cell P h (s - 6) ah endH (by omega)"],["ng_p_d","actual_ng_cell P p (s - 6) ap endP (by omega)"],
    ["true_uv","have trueUV : TrueUVAt W u v q (s - 6) := by"],["rejoin","have rejoined : ReversedHNineAt W P q h p g u v (s - 6) := by"],
    ["same_full_nine","Or.inl hpDNine.1, hpDNine.2.1, atD, hDOut, hDInner"],
    ["same_full_uv","pDOut, pDInner, trueUV, Or.inl (Or.inl ⟨qDOne, qDOut, qDPorts.2⟩)"]
  ])put("actual."+id,has(span));
  for(const first of["rcases earlier.1 with","have sNine :"]){
    for(const next of["have uN :=","have aNEmitted :=","have qNEmitted :=","have qDEmitted :="])put("room_order."+first+"."+next,before(first,next));
  }
  for(const [id,a,b]of[
    ["same_a_bound","have rDBound :","have qDOne :"],
    ["same_q_prior","have qDModes :","have qDOne :"],
    ["same_h_bound","have hDBound :","have hpDNine :"],
    ["same_before_d","have atD :=","have rejoined :"],
    ["source_i_bound","have sNine :","have atD :="]
  ])put("ordering."+id,before(a,b));
  const claims=[
    "u (s - 5) = 12 ∧ v (s - 5) = 6",
    "carry u (s - 5) = 1 ∧ carry v (s - 5) = 0",
    "carry u (W - (s - 5)) = 1 ∧ carry v (W - (s - 5)) = 0",
    "r (s - 5) = 5 ∧ carry r (s - 5) = 1 ∧ carry r (W - (s - 5)) = 0",
    "a (s - 6) = 4 + 9 * carry a (s - 5)",
    "carry a (L - (s - 6)) = carry a (s - 5)",
    "r (s - 6) + carry a (s - 5) ≤ 13 + carry a (s - 6)",
    "r (s - 6) ≤ 14",
    "q (s - 6) = 1 ∨ q (s - 6) = 9 ∨ q (s - 6) = 10",
    "have uEleven : u (s - 6) = 11",
    "have rFifteen : r (s - 6) = 15",
    "have uTwelve : u (s - 6) = 12",
    "have rSixteen : r (s - 6) = 16",
    "have qDOne : q (s - 6) = 1",
    "u (s - 6) = 9 ∧ v (s - 6) = 0",
    "carry u (s - 6) = 1 ∧ carry v (s - 6) = 1",
    "carry u (W - (s - 6)) = 1 ∧ carry v (W - (s - 6)) = 0",
    "r (s - 6) = 9 ∧ carry r (s - 6) = 1 ∧ carry r (W - (s - 6)) = 0",
    "a (s - 7) = 5 + 9 * carry a (s - 6)",
    "carry a (L - (s - 7)) = carry a (s - 6)",
    "r (s - 6) = 14 ∧ carry r (s - 6) = 1 ∧ carry r (W - (s - 6)) = 1",
    "carry a (s - 5) = 0 ∧ carry a (s - 6) = 1",
    "a (s - 6) = 4 ∧ a (s - 7) = 9",
    "carry a (s - 7) = 1 ∧ carry a (L - (s - 7)) = 0",
    "h (s - 5) = 4 ∧ p (s - 5) = 9",
    "carry h (s - 5) = 1 ∧ carry h (P - (s - 5)) = 0",
    "carry p (s - 5) = 0 ∧ carry p (P - (s - 5)) = 1",
    "have hDBound : h (s - 6) ≤ 11",
    "h (s - 6) = 9 ∧ p (s - 6) = 9",
    "carry h (s - 6) = 1 ∧ carry h (P - (s - 6)) = 0",
    "carry p (s - 6) = 0 ∧ carry p (P - (s - 6)) = 1"
  ];
  for(let j=0;j<claims.length;j++)put("actual.claim."+j,has(claims[j]));
  const publicClaims=claims.filter(x=>!x.startsWith("have ")&&!x.includes("∨ q"));
  for(let j=0;j<publicClaims.length;j++)put("public.retained_claim."+j,norm(profile.body).includes(norm(publicClaims[j])));
  put("profile.entire_entrance_first",norm(profile.body).startsWith("HighNineU11ZeroEntranceAt L W P a r u v q h p g s ∧ HighNineU11EarlierQOneAt W P q h p g (s - 4) ∧"));
  put("profile.actual_rejoin",profile.body.includes("ReversedHNineAt W P q h p g u v (s - 6)"));
  const rejoin=api.supplied_and_used_contracts.find(x=>x.name==="ReversedHNineAt");
  eq("rejoin.owner",rejoin.owner,"c3ed5ef496a8cf812b993b1f091b2191160cd1c4");
  put("rejoin.full_uv",rejoin.body.includes("TrueUVAt W u v q i"));
  put("rejoin.full_guard",rejoin.body.includes("GrowingCoupledNineAt W P q h p g i"));
  eq("source.no_ByContra",/\bby_contra\b/.test(P.scanLean(source)),false);
  eq("source.no_placeholder",/\b(?:sorry|admit|axiom|native_decide|run_tac)\b/.test(P.scanLean(source)),false);
  eq("source.no_Mathlib",/^import.*Mathlib/m.test(source),false);
  eq("source.no_unsafe",/\bunsafe\b/.test(P.scanLean(source)),false);
  eq("source.reserved_prefix_binder",/\b(?:have|let)\s+prefix\b|\(prefix\s*:/.test(P.scanLean(source)),false);
  const sourceOpens=source.match(/^open .+$/gm)||[];
  const ownAudit=A(input.public,AP);
  for(const x of ownAudit){put("namespace."+x.query,gen.section.includes("open "+endpoint.namespace));for(const o of sourceOpens)put("namespace."+x.query+"."+o,gen.section.includes(o));}
  const pc=parse("parent_complete"),receipt=parse("parent_receipt"),report=parse("parent_report"),decision=parse("parent_decision");
  eq("parent.complete",H.ident(input.parent_complete),api.construction.parent_complete);
  eq("parent.receipt",H.ident(input.parent_receipt),api.construction.parent_receipt);
  eq("parent.receipt_complete",receipt.complete,H.ident(input.parent_complete));
  eq("parent.source",pc.selected.source,H.ident(input.parent_source));
  for(const m of pc.members){eq("parent.member."+m.path,H.ident(m.body),m.identity);}
  eq("parent.members",pc.members.length,18);eq("parent.report_source",report.selected_source,H.ident(input.parent_source));
  eq("parent.report_total",report.total,4506);eq("parent.report_passed",report.passed,4506);eq("parent.report_failed",report.failed,0);
  eq("parent.report_identity",decision.verification.report,H.ident(input.parent_report));
  eq("parent.pending",api.construction.parent_peer_status,"PENDING_AGENT295_AT_CONSTRUCTION");
  const binding=parse("later_binding"),gp=parse("grandparent_peer_decision"),gr=parse("grandparent_peer_receipt");
  eq("binding.selected",api.construction.later_grandparent_binding,H.ident(input.later_binding));
  eq("binding.historical_source",binding.historical_child.source,H.ident(input.parent_source));
  eq("binding.historical_complete",binding.historical_child.complete,H.ident(input.parent_complete));
  eq("binding.unchanged",binding.historical_child_changed,false);
  eq("binding.pending_unchanged",binding.historical_parent_pending_marker_changed,false);
  eq("binding.peer_decision",binding.later_dcaedf_peer.decision,H.ident(input.grandparent_peer_decision));
  eq("binding.peer_receipt",binding.later_dcaedf_peer.receipt,H.ident(input.grandparent_peer_receipt));
  eq("binding.peer_source",binding.later_dcaedf_peer.source,gp.selected.source);
  eq("binding.peer_complete",binding.later_dcaedf_peer.complete,gr.complete);
  eq("binding.peer_total",gp.independent.counts.total,6613);eq("binding.peer_passed",gp.independent.counts.passed,6613);
  eq("binding.peer_topics",gp.independent.counts.mathematical_topics,42);
  eq("binding.records",binding.later_dcaedf_peer.whole_read_records.length,10);
  for(const r of binding.later_dcaedf_peer.whole_read_records)eq("binding.record."+r.path,r.matched,true);
  eq("binding.new_parent_peer",binding.new_hq9x_peer_claim,false);eq("binding.native",binding.native,false);
  eq("supply.source",supply.selected,sourceId);eq("supply.api",supply.api,H.ident(input.api));
  eq("supply.original17",supply.raw17.exact_inputs,exactInputs);eq("supply.parent_first",supply.raw17.parent_first,true);
  eq("supply.guards",supply.guard.joint,["u s = 11","carry r (s + 1) = 0","carry r s = 0","q (s - 5) = 12"]);
  for(const f of["fresh_row","fresh_exit","fresh_count","actual_wrapper","raw_FirstGReturn_PostReturn"])eq("supply."+f,supply.raw17[f],false);
  eq("supply.new_premises",supply.raw17.new_caller_premises,0);eq("supply.new_room",supply.maps.new_room_premise,false);
  eq("supply.new_bound",supply.entry_bound.new_caller_bound,false);eq("supply.i_bound",supply.entry_bound.i_minimum,7);
  eq("supply.s_bound",supply.entry_bound.s_minimum,9);eq("supply.same_exit",supply.before.selected_exit_unchanged,true);
  eq("supply.current_UV_ordinary",supply.result.current_UV_ordinary,[1,1]);
  eq("supply.outgoing_UV_ordinary",supply.result.outgoing_UV_ordinary,[1,0]);
  eq("supply.rejoin_owner",supply.result.rejoin.owner,rejoin.owner);
  eq("supply.rejoin_name",supply.result.rejoin.qualified,rejoin.qualified);
  for(const f of["whole_high_Q9_exclusion","whole_U11_exclusion","count1_excluded","rho_one_modified","sigma_one_modified","raw_FirstGReturn_PostReturn","new_actual_wrapper","new_entry_minimality","imported_Q18_equality","fixed_i","new_occurrence","false_old_phase_cast"])eq("scope."+f,api.scope[f],false);
  for(const f of["both_A1_10_retained","preceding_Q3_Q8_Q17_unchanged"])eq("scope."+f,api.scope[f],true);
  eq("scope.native",api.native,false);
  for(const f of["count1_open","both_A1_10","preceding_Q3_Q8_Q17_open","rho1_sigma0_regular_R4_open","sigma1_open","R9_and_R14_open","no_global_occurrence_exclusion"])eq("remaining."+f,supply.remaining[f],true);
  eq("equations.source",equations.source,sourceId);eq("equations.count",equations.equations.length,14);eq("equations.guard",equations.actual_guards,supply.guard.joint);
  eq("topics.source",topics.source,sourceId);eq("topics.count",topics.topics.length,46);eq("topics.unique",new Set(topics.topics.map(x=>x.id)).size,46);
  for(const t of topics.topics)eq("topic."+t.id,t.disposition,"SOURCE_INSPECTED_UNCOMPILED");
  put("history.native_present",Object.prototype.hasOwnProperty.call(history,"native"));eq("history.native_numeric",history.native,0);
  eq("history.source",history.selected_source,sourceId);eq("history.source_changes",history.source_changes_after_publication,0);
  for(const f of["host","provider","ref","scalar_enumeration"])eq("history."+f,history[f],0);
  eq("history.reset",history.events[1].kind,"RUNTIME_REPLACEMENT");
  for(const k of["supply","equations"]){eq("history.recovery."+k,history.events[2][k].selected,H.ident(input[k]));eq("history.retry."+k,history.events[2][k].exact_prepared_retry,true);eq("history.readback."+k,history.events[2][k].whole_readback,true);}
  const passed=records.filter(x=>x.pass).length;
  return{schema:"p196.replayable_source_data_report.v1",status:passed===records.length?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"CHANGES_REQUESTED_SOURCE_DATA",selected_source:sourceId,total:records.length,passed,failed:records.length-passed,records,mathematical_topics:topics.topics.length,
    execution:{cloud_javascript_source_data:true,lean:false,native:false,host:false,provider:false,ref:false,scalar_enumeration:false},
    qualification:"Exact source identities, declaration/type/body assertions, literal parent retention, inverse, original chronology and shared actual-cut source joins. This is not Lean elaboration, an independent mathematical peer or native admission."};
}