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
  eq("own.names",names,api.own_declarations.map(x=>x.name));eq("own.count",names.length,6);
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
  eq("audit.public_counts",gen.public_counts,{assertions:2,arguments:36,complete_body_assertions:1,terminal_exact_rfl_subset:1});
  eq("audit.full_counts",gen.full_counts,{assertions:456,arguments:4585,complete_body_assertions:264,terminal_exact_rfl_subset:258});
  eq("audit.api_public_counts",api.counts.public,gen.public_counts);eq("audit.api_full_counts",api.counts.full,gen.full_counts);
  eq("audit.inverse_generator",inverse.audits.generator,H.ident(input.generator));
  eq("audit.inverse_parent",inverse.audits.parent_full,H.ident(input.parent_full));
  eq("audit.inverse_section",inverse.audits.own_section,H.ident(gen.section));
  eq("audit.inverse_parent_count",inverse.audits.literal_parent_assertions,454);eq("audit.inverse_added_count",inverse.audits.added_assertions,2);
  const inherited=A(input.parent_full,AP),own=A(input.public,AP),all=A(input.full,AP),expected=[...inherited,...own];
  eq("audit.inherited_count",inherited.length,454);eq("audit.own_count",own.length,2);eq("audit.total",all.length,456);
  for(let n=0;n<expected.length;n++)for(const f of["query","block","binders","type","proof","args"])eq("audit.literal."+n+"."+f,all[n][f],expected[n][f]);
  const fullMap=new Map(all.map(x=>[x.query,x]));eq("audit.unique",fullMap.size,all.length);
  eq("contracts.count",api.supplied_and_used_contracts.length,104);
  eq("contracts.parent_literal",api.supplied_and_used_contracts.slice(0,102),parentApi.supplied_and_used_contracts);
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
  const parent=P.apiDecl(input.parent_source,"high_nine_u11_twelve_from_older_history",H.ident(input.parent_source).git_blob);
  const endpoint=P.apiDecl(source,"high_nine_u11_no_twelve_from_older_history",sourceId.git_blob);
  const data=P.apiDecl(source,"HighNineU11NoTwelveData",sourceId.git_blob);
  const actual=P.apiDecl(source,"actual_u11_twelve_impossible",sourceId.git_blob);
  const names17=["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"];
  eq("original17.names",endpoint.args,names17);eq("original17.parent_names",parent.args,names17);
  eq("original17.binders",endpoint.binders,parent.binders);eq("original17.first_type",endpoint.type.slice(0,parent.type.length+4),"("+parent.type+") ∧");
  eq("original17.api_parent",api.original17.parent_declaration,parent);eq("original17.api_child",api.original17.child_declaration,endpoint);
  eq("original17.new_premises",api.original17.new_caller_premises,0);
  for(const f of["new_exit","new_count","new_entry"])eq("original17."+f,api.original17[f],false);
  eq("data.arity",data.arity,19);eq("endpoint.arity",endpoint.arity,17);eq("actual.arity",actual.arity,14);
  eq("data.complete_body",norm(data.body),"HighNineU11TwelveData L W P J a r u v q h p g b c e f i s count ∧ (u s = 11 → carry r (s + 1) = 0 → carry r s = 0 → q (s - 5) ≠ 12)");
  eq("actual.return",actual.type,"False");
  for(const[id,span]of[
    ["parent_once","have retained := high_nine_u11_twelve_from_older_history"],
    ["same_original_input","L W P J a r u v q h p g b c e f old"],
    ["retained_first","refine ⟨retained, ?_⟩"],
    ["same_quantifiers","intro k positiveK before i highExit count positive bounded walk nine"],
    ["same_call","retained.2 k positiveK before i highExit count positive bounded walk nine"],
    ["same_full_data","refine ⟨sameExit, data, ?_⟩"],
    ["guard","intro eleven sigmaZero rhoZero twelve"],
    ["same_profile","obtain ⟨_countOne, _iSeven, profile⟩ := data.2 eleven sigmaZero rhoZero twelve"],
    ["same_actual_system","(i + 2 * count) old.1.1.1 profile"]
  ])put("endpoint."+id,norm(endpoint.body).includes(norm(span)));
  eq("endpoint.parent_call_count",endpoint.body.split("high_nine_u11_twelve_from_older_history").length-1,1);
  const body=actual.body,has=x=>norm(body).includes(norm(x)),before=(a,b)=>body.indexOf(a)>=0&&body.indexOf(b)>body.indexOf(a);
  for(const[id,span]of[
    ["full_profile","rcases profile with"],
    ["current_uv","rcases dUV with ⟨qOne, _uNine, _vZero, uOrdinary, vOrdinary, uReflected, vReflected⟩"],
    ["actual_rejoin","rcases rejoined with ⟨_hChoice, _pValue, _wholeBefore, _hOut, _hInner, _pOut, _pInner, _trueUV, qActualModes⟩"],
    ["original_system","rcases system with"],
    ["e_positive","have ePositive : 0 < s - 7 := by omega"],
    ["z_positive","have zPositive : 0 < s - 8 := by omega"],
    ["d_shift","have dPrevious : s - 6 - 1 = s - 7 := by omega"],
    ["e_shift","have ePrevious : s - 7 - 1 = s - 8 := by omega"],
    ["q_actual_branches","rcases qActualModes with (one | ten) | (eight | seventeen)"],
    ["q_actual_ports","carry q (s - 5) = 0 ∧ carry q (W - (s - 6)) = 0"],
    ["q_prior_quotients","folded_carry_transition q W (s - 7) (by omega) aq.2.2.2.1"],
    ["q_growing","actual_growing_eq W q (s - 6) aq endQ (by omega) (by omega)"],
    ["q_modes","have qEModes : q (s - 7) = 8 ∨ q (s - 7) = 17"],
    ["actual_u","actual_ng_cell W u (s - 7) au endU (by omega)"],
    ["actual_v","actual_ng_cell W v (s - 7) av endV (by omega)"],
    ["u_shared_cuts","rw [eNext, mapU (s - 7) (by omega), uOrdinary, uReflected] at uE"],
    ["v_shared_cuts","rw [eNext, mapV (s - 7) (by omega), vOrdinary, vReflected] at vE"],
    ["u_lower","have uELarge : 16 ≤ u (s - 7)"],
    ["same_r_out","have rDOrdinary : carry r (s - 6) = 1"],
    ["actual_r","actual_ng_cell W r (s - 7) ar endR (by omega)"],
    ["r_shared_cut","rw [eNext, mapR (s - 7) (by omega), rDOrdinary] at rE"],
    ["r_lower","have rELarge : 17 ≤ r (s - 7)"],
    ["actual_a_quotient","folded_carry_transition a L (s - 8) (by omega) aa.2.2.2.1"],
    ["actual_a_growing","actual_growing_eq L a (s - 7) aa endA ePositive (by omega)"],
    ["actual_a_outer","rw [eNext, ePrevious, mapA (s - 7) (by omega)] at aEEmitted"],
    ["both_r_cases","rcases rModes with nine | fourteen"],
    ["nine_actual_A","rw [aEValue, aEBack] at aEEmitted"],
    ["fourteen_actual_A","rw [aDOrdinary, aENine, aEOrdinary, aEBack] at aEEmitted"],
    ["nine_upper","have rEUpper : r (s - 7) ≤ 15"],
    ["fourteen_upper","have rEUpper : r (s - 7) ≤ 9"]
  ])put("actual."+id,has(span));
  for(const[a,b]of[
    ["rcases profile with","have qD :="],
    ["have ePositive :","have uE :="],
    ["have zPositive :","have aZQuot :="],
    ["have uELarge :","have rELarge :"],
    ["have rELarge :","have aEEmitted :="],
    ["have aZQuot :=","have rEUpper :"]
  ])put("ordering."+a+"."+b,before(a,b));
  eq("actual.same_prior_quotient_branches",body.split("rw [aEBack] at aZQuot").length-1,2);
  put("actual.same_R_upper_subject",body.includes("r (s - 7) ≤ 15")&&body.includes("r (s - 7) ≤ 9")&&body.includes("17 ≤ r (s - 7)"));
  const parentProfile=parentApi.own_declarations.find(x=>x.name==="HighNineU11TwelveAt");
  put("parent.current_UV_ordinary11",norm(parentProfile.body).includes("carry u (s - 6) = 1 ∧ carry v (s - 6) = 1"));
  put("parent.current_UV_reflected10",norm(parentProfile.body).includes("carry u (W - (s - 6)) = 1 ∧ carry v (W - (s - 6)) = 0"));
  put("parent.R9_full_A",norm(parentProfile.body).includes("a (s - 7) = 5 + 9 * carry a (s - 6) ∧ carry a (L - (s - 7)) = carry a (s - 6)"));
  put("parent.R14_full_A",norm(parentProfile.body).includes("carry a (s - 5) = 0 ∧ carry a (s - 6) = 1 ∧ a (s - 6) = 4 ∧ a (s - 7) = 9 ∧ carry a (s - 7) = 1 ∧ carry a (L - (s - 7)) = 0"));
  put("parent.room",norm(parentProfile.body).includes("9 ≤ s ∧ s + 1 < L"));
  put("parent.before_rejoin",parentProfile.body.includes("ReversedHNineAt W P q h p g u v (s - 6)"));
  const rejoin=api.supplied_and_used_contracts.find(x=>x.name==="ReversedHNineAt");
  eq("rejoin.owner",rejoin.owner,"c3ed5ef496a8cf812b993b1f091b2191160cd1c4");
  put("rejoin.full_GrowingNine",rejoin.body.includes("GrowingCoupledNineAt W P q h p g i"));
  put("rejoin.full_TrueUV",rejoin.body.includes("TrueUVAt W u v q i"));
  for(const[word,re]of[["by_contra",/\bby_contra\b/],["placeholder",/\b(?:sorry|admit|axiom|native_decide|run_tac)\b/],["unsafe",/\bunsafe\b/],["reserved_prefix",/\b(?:have|let)\s+prefix\b|\(prefix\s*:/]])eq("source.no_"+word,re.test(P.scanLean(source)),false);
  eq("source.no_Mathlib",/^import.*Mathlib/m.test(source),false);
  const opens=source.match(/^open .+$/gm)||[];
  for(const row of own){put("audit.namespace."+row.query,gen.section.includes("open "+endpoint.namespace));for(const o of opens)put("audit.open."+row.query+"."+o,gen.section.includes(o));}
  eq("supply.selected",supply.selected,sourceId);eq("supply.api",supply.api,H.ident(input.api));eq("supply.original17",supply.raw17.exact_inputs,names17);eq("supply.parent_first",supply.raw17.whole_parent_first,true);
  eq("supply.guard",supply.guard,["u s = 11","carry r (s + 1) = 0","carry r s = 0"]);
  for(const f of["new_row","new_count","new_entry","new_exit"])eq("supply."+f,supply.raw17[f],false);
  eq("supply.new_caller_premises",supply.raw17.new_caller_premises,0);eq("supply.room_premise",supply.indices.external_room_premise,false);
  eq("supply.current_U",supply.actual_ports.U_current_ordinary,1);eq("supply.current_V",supply.actual_ports.V_current_ordinary,1);
  eq("supply.outgoing_U",supply.actual_ports.U_outgoing_ordinary,1);eq("supply.outgoing_V",supply.actual_ports.V_outgoing_ordinary,0);
  eq("supply.R_lower",supply.joint_contradiction.same_R_lower,17);eq("supply.R9_upper",supply.joint_contradiction.R9_actual_A_upper,15);eq("supply.R14_upper",supply.joint_contradiction.R14_actual_A_upper,9);
  for(const f of["Q3_Q8_Q17_retained","original_A1_10_retained","rho1_retained","sigma1_retained","same_count1_j_retained"])eq("remaining."+f,supply.scope[f],true);
  for(const f of["whole_U11_exclusion","whole_high_Q9_exclusion","raw_FirstGReturn_PostReturn","old_phase_cast","fixed_i","new_occurrence"])eq("scope."+f,supply.scope[f],false);
  eq("equations.source",equations.source,sourceId);eq("equations.count",equations.equations.length,11);
  eq("topics.source",topics.source,sourceId);eq("topics.count",topics.topics.length,36);eq("topics.unique",new Set(topics.topics.map(x=>x.id)).size,36);
  for(const t of topics.topics)eq("topic."+t.id,t.disposition,"SOURCE_INSPECTED_UNCOMPILED");
  const pc=parse("parent_complete"),pr=parse("parent_receipt"),pReport=parse("parent_report");
  eq("parent.complete",H.ident(input.parent_complete),api.construction.parent_complete);
  eq("parent.receipt",H.ident(input.parent_receipt),api.construction.parent_receipt);
  eq("parent.receipt_join",pr.complete,H.ident(input.parent_complete));eq("parent.source",pc.selected.source,H.ident(input.parent_source));
  for(const m of pc.members)eq("parent.member."+m.path,H.ident(m.body),m.identity);
  eq("parent.member_count",pc.members.length,19);eq("parent.report_total",pReport.total,4700);eq("parent.report_passed",pReport.passed,4700);eq("parent.report_failed",pReport.failed,0);
  eq("parent.report_source",pReport.selected_source,H.ident(input.parent_source));eq("parent.pending",api.construction.parent_peer_status,"PENDING_NOT_CLAIMED_AT_CONSTRUCTION");
  const correction=parse("count_correction");
  eq("observer.source",correction.source,sourceId);eq("observer.source_audits_changed",correction.source_audits_changed,false);
  eq("observer.original_generator",H.ident(input.original_generator),correction.preserved.generator);eq("observer.original_api",H.ident(input.original_api),correction.preserved.api);eq("observer.original_inverse",H.ident(input.original_inverse),correction.preserved.inverse);
  eq("observer.generator_forward",input.original_generator.replace(correction.generator_one_span.before,()=>correction.generator_one_span.after),input.generator);
  eq("observer.generator_reverse",input.generator.replace(correction.generator_one_span.after,()=>correction.generator_one_span.before),input.original_generator);
  eq("observer.generator_forward_flag",correction.generator_one_span.forward_exact,true);
  eq("observer.generator_reverse_flag",correction.generator_one_span.reverse_exact,true);
  eq("observer.api_forward",input.original_api.replace(correction.api_one_span.before,correction.api_one_span.after),input.api);
  eq("observer.api_reverse",input.api.replace(correction.api_one_span.after,correction.api_one_span.before),input.original_api);
  const oldInv=parse("original_inverse");oldInv.audits.generator=correction.inverse_record_delta.after;eq("observer.inverse_forward",JSON.stringify(oldInv,null,2)+"\n",input.inverse);
  eq("observer.body_convention",correction.selected.counts.full_complete,[456,4585,264]);eq("observer.terminal_subset",correction.selected.counts.terminal_subset,258);
  const oldGen=Function("return "+input.original_generator)()({helper:input.helper,parser_carrier:input.parser_carrier,source,parent_full:input.parent_full});
  eq("observer.public_unchanged",oldGen.publicBody,input.public);eq("observer.full_unchanged",oldGen.fullBody,input.full);
  eq("observer.original_count",oldGen.full_counts.complete_body_assertions,269);
  eq("history.source",history.selected_source,sourceId);eq("history.source_changes",history.source_changes_after_publication,0);
  eq("history.count_correction",history.observer_count_correction,H.ident(input.count_correction));
  put("history.native_present",Object.prototype.hasOwnProperty.call(history,"native"));eq("history.native_numeric",history.native,0);
  for(const f of["host","provider","ref","scalar_enumeration"])eq("history."+f,history[f],0);
  const passed=records.filter(x=>x.pass).length;
  return{schema:"p196.replayable_source_data_report.v1",status:passed===records.length?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"CHANGES_REQUESTED_SOURCE_DATA",selected_source:sourceId,total:records.length,passed,failed:records.length-passed,records,mathematical_topics:topics.topics.length,
    execution:{cloud_javascript_source_data:true,lean:false,native:false,host:false,provider:false,ref:false,scalar_enumeration:false},
    qualification:"Exact source/API/body assertions, original parent retention, shared-cut source joins, inverse and custody checks. No Lean elaboration, independent mathematical peer or native admission."};
}