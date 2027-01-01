function check(input,manifest){
  const {H,P}=Function(input.helper)();
  const carrier=input.parser_carrier,cut=carrier.slice(0,carrier.indexOf("\nfunction "))+"\n";
  const {P:AP,A}=Function(cut+";return {P,A};")();
  const rows=[],put=(id,pass)=>rows.push({id,pass:pass===true});
  const eq=(id,a,b)=>put(id,JSON.stringify(a)===JSON.stringify(b));
  const norm=x=>P.scanLean(x).replace(/\s+/g," ").trim();
  const parse=k=>JSON.parse(input[k]),by={};
  for(const x of manifest.inputs){
    const b=input[x.key];put("input."+x.key+".present",typeof b==="string");if(typeof b!=="string")continue;
    const observed=H.ident(b);for(const f of["bytes","sha256","git_blob"])eq("input."+x.key+"."+f,observed[f],x.identity[f]);
    by[observed.git_blob]=b;
  }
  const api=parse("api"),inverse=parse("inverse"),supply=parse("supply"),equations=parse("equations"),reuse=parse("reuse"),topics=parse("topics"),history=parse("history");
  const sid=H.ident(input.source),own=api.own_declarations;
  eq("selected.source",api.selected.source,sid);eq("selected.public",api.selected.public_audit,H.ident(input.public));eq("selected.full",api.selected.full_audit,H.ident(input.full));
  eq("manifest.source",manifest.selected_source,sid);
  const names=[...P.scanLean(input.source).matchAll(/^(?:private )?(?:def|theorem|abbrev|lemma)\s+([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
  eq("own.names",names,["earlier_q_one_from_before_ports","u11_earlier_q_one_same_corridor"]);eq("own.count",own.length,2);
  for(const d of own){const actual=P.apiDecl(input.source,d.name,sid.git_blob);for(const f of["qualified","kind","header","binders","type","args","body","declaration"])eq("own."+d.name+"."+f,actual[f],d[f]);}
  const generic=own[0],caller=own[1];
  eq("generic.args",generic.args,["W","P","q","h","p","g","k","n","before","inside","qOne","qEight","flat"]);
  eq("generic.arity",generic.arity,13);eq("generic.result",norm(generic.type),"HighNineU11EarlierQOneAt W P q h p g (4 + n)");
  eq("generic.no_defs",own.filter(d=>d.kind==="def").length,0);
  const original=P.apiDecl(input.parent274077,"actual_u11_earlier_q_one",H.ident(input.parent274077).git_blob);
  for(const f of["header","binders","type","args","body","declaration"])eq("original.core."+f,api.original_proof_owner.private_core[f],original[f]);
  eq("caller.arity",caller.arity,27);eq("caller.exact_old_binders",caller.binders,original.binders);eq("caller.exact_old_args",caller.args,original.args);
  eq("caller.result",norm(caller.type),"HighNineU11ZeroEntranceAt L W P a r u v q h p g s ∧ 7 ≤ i ∧ HighNineU11EarlierQOneAt W P q h p g (s - 4)");
  eq("source.owner274077",api.source_preservation.source274077,H.ident(input.parent274077));eq("source.owner56751",api.source_preservation.source56751,H.ident(input.chronology56751));eq("source.ownerdc2f86",api.source_preservation.sourcedc2f86,H.ident(input.parent_source));
  eq("source.no_old_changes",api.source_preservation.prior_source_mutations,0);eq("source.no_raw17",api.source_preservation.new_raw17_wrapper,false);
  let f=input.initial_source;
  for(const e of inverse.source.spans){eq("source.span."+e.id+".before_count",f.split(e.before).length-1,1);f=f.replace(e.before,()=>e.after);}
  eq("source.forward",f,input.source);let b=input.source;
  for(const e of [...inverse.source.spans].reverse()){eq("source.span."+e.id+".after_count",b.split(e.after).length-1,1);b=b.replace(e.after,()=>e.before);}
  eq("source.reverse",b,input.initial_source);eq("source.inverse_initial",inverse.source.initial,H.ident(input.initial_source));eq("source.inverse_selected",inverse.source.selected,sid);
  eq("source.exact_span_count",inverse.source.spans.length,3);eq("source.source274077_unchanged",inverse.source274077_unchanged,H.ident(input.parent274077));
  const cp=inverse.caller_literal_prefix;
  eq("caller.prefix_owner",cp.owner,H.ident(input.parent274077));
  eq("caller.prefix_original",cp.body,original.declaration.slice(original.declaration.indexOf(cp.before_start),original.declaration.indexOf(cp.before_end)));
  eq("caller.prefix_selected_once",caller.declaration.split(cp.body).length-1,1);
  let generator=input.parent_generator;
  for(const e of inverse.generator_reuse.changes){eq("generator.span",generator.split(e.before).length-1,1);generator=generator.replace(e.before,()=>e.after);}
  eq("generator.forward",generator,input.generator);
  for(const e of [...inverse.generator_reuse.changes].reverse())generator=generator.replace(e.after,()=>e.before);
  eq("generator.reverse",generator,input.parent_generator);
  const gen=Function("return "+input.generator)()({helper:input.helper,parser_carrier:input.parser_carrier,source:input.source,parent_full:input.parent_full});
  eq("audit.public_regenerated",gen.publicBody,input.public);eq("audit.full_regenerated",gen.fullBody,input.full);
  const expectedPublic={assertions:2,arguments:40,complete_body_assertions:0,terminal_exact_rfl_subset:0};
  const expectedFull={assertions:458,arguments:4625,complete_body_assertions:264,terminal_exact_rfl_subset:258};
  eq("audit.public_counts",gen.public_counts,expectedPublic);eq("audit.full_counts",gen.full_counts,expectedFull);
  eq("audit.api_public",api.counts.public,expectedPublic);eq("audit.api_full",api.counts.full,expectedFull);
  eq("audit.inverse_generator",inverse.audits.generator,H.ident(input.generator));eq("audit.inverse_parent",inverse.audits.parent,H.ident(input.parent_full));
  eq("audit.inverse_section",inverse.audits.own_section,gen.section);eq("audit.inverse_section_identity",inverse.audits.own_section_identity,H.ident(gen.section));
  const parent=A(input.parent_full,AP),pub=A(input.public,AP),all=A(input.full,AP);
  eq("audit.inherited_count",parent.length,456);eq("audit.public_count",pub.length,2);eq("audit.total",all.length,458);
  const expected=[...parent,...pub];for(let i=0;i<expected.length;i++)for(const f of["query","block","binders","type","proof","args"])eq("audit.literal."+i+"."+f,all[i][f],expected[i][f]);
  const fullMap=new Map(all.map(x=>[x.query,x]));eq("audit.unique",fullMap.size,all.length);
  for(let i=0;i<own.length;i++){const exp=A(P.publicExample(own[i])+"\n\n#print axioms "+own[i].qualified,AP)[0];for(const f of["query","binders","type","proof","args"])eq("audit.public_exact."+i+"."+f,pub[i][f],exp[f]);}
  eq("audit.own_namespace_before_examples",input.public.indexOf("open "+generic.namespace)<input.public.indexOf("example"),true);
  eq("audit.own_import",input.public.split("\n")[0],"import P196."+generic.namespace);
  eq("contracts.count",api.supplied_and_used_contracts.length,16);
  for(const d of api.supplied_and_used_contracts){
    const owner=by[d.owner];put("contract."+d.qualified+".owner",typeof owner==="string");if(typeof owner!=="string")continue;
    const actual=P.apiDecl(owner,d.name,d.owner);for(const f of["header","binders","type","body","args","declaration","qualified"])eq("contract."+d.qualified+"."+f,actual[f],d[f]);
    const audit=fullMap.get(actual.qualified);put("contract."+d.qualified+".audit_present",!!audit);if(!audit)continue;
    if(actual.qualified==="DecimalDigits.carry"){
      eq("contract.carry.body",norm(d.declaration),"def carry (q : Nat → Nat) : Nat → Nat | 0 => 0 | i + 1 => (q i + carry q i) / 10");
      eq("contract.carry.audit",norm(audit.type),"DecimalDigits.carry q = (fun n => match n with | 0 => 0 | i + 1 => (q i + DecimalDigits.carry q i) / 10)");
      eq("contract.carry.proof",norm(audit.proof),"funext n cases n <;> rfl");
    }else{
      const exp=A(P.publicExample(actual)+"\n\n#print axioms "+actual.qualified,AP)[0];
      for(const f of["binders","type","proof"])eq("contract."+d.qualified+".audit_"+f,norm(audit[f]),norm(exp[f]));
    }
  }
  eq("assessment.count",api.assessment_only_contracts.length,4);
  for(const d of api.assessment_only_contracts){const owner=by[d.owner];put("assessment."+d.name+".owner",typeof owner==="string");if(typeof owner!=="string")continue;const actual=P.apiDecl(owner,d.name,d.owner);for(const f of["header","type","body","args","declaration","qualified"])eq("assessment."+d.name+"."+f,actual[f],d[f]);}
  const has=(body,span)=>norm(body).includes(norm(span));
  const pos=(body,a,b)=>body.indexOf(a)>=0&&body.indexOf(b)>body.indexOf(a);
  for(const[id,span]of[
    ["before_n","have atN := before n (by omega)"],["before_n1","have atW := before (n + 1) (by omega)"],["before_n2","have atZ := before (n + 2) inside"],
    ["actual_hp_z","have hpZ := atZ.1.2.1"],["actual_hp_w","have hpW := atW.1.2.1"],["actual_hp_n","have hpN := atN.1.2.1"],
    ["actual_q_z","have qZ := atZ.2.1"],["actual_q_w","have qW := atW.2.1"],["actual_q_n","have qN := atN.2.1"],
    ["q8_inner_bound","qZInnerBit"],["actual_q_outer","qWOuter"],["actual_q_prior","qWPrevious"],
    ["false_mode_q0","have qNZero : q (3 + n) = 0"],["same_h12","have requiredH : h (3 + n) = 12"],
    ["same_h_upper","have upperH : h (3 + n) ≤ 10"],["previous_q3_12","q (3 + n) = 3 ∨ q (3 + n) = 12"],
    ["previous_q8_17","q (3 + n) = 8 ∨ q (3 + n) = 17"],["full_flat","have actualFlat : FlatNineAt P h p g (4 + n)"],
    ["same_nine_band","atW.1.1"],["literal_result","refine ⟨atW, qOne, ?_, ?_, ?_, ?_, ?_⟩"]
  ])put("generic."+id,has(generic.body,span));
  eq("generic.before_count",([...generic.body.matchAll(/\bbefore\s+(?:n|\()/g)]).length),3);
  eq("generic.no_map_evaluation",/actual_ng_cell|actual_growing_eq|folded_carry_transition|carry_bounded/.test(generic.body),false);
  eq("generic.no_terminal_Q10",/highExit|countOne|qBackT|HighNineU11ZeroEntranceAt/.test(generic.body),false);
  eq("generic.no_width_shift",/W - \(4 \+ n\) \+ 1 =/.test(generic.body),false);
  for(const[id,span]of[
    ["profile_first","refine ⟨profile, ?_⟩"],["same_system","have system := old.1.1.1"],
    ["q4","qFour"],["u5","uFiveZero"],["q6","have qSix : q 6 = 8 ∨ q 6 = 17"],
    ["i7","have iSeven : 7 ≤ i"],["corridor","have corridor : i - 6 + 2 < k := by omega"],
    ["same_w","have oneIndex : 4 + (i - 6) = s - 4 := by omega"],
    ["same_z","have eightIndex : 5 + (i - 6) = s - 3 := by omega"],
    ["same_call","earlier_q_one_from_before_ports W P q h p g k (i - 6) before corridor"],
    ["same_q1","(by simpa only [oneIndex] using qOne)"],["same_q8","(by simpa only [eightIndex] using qEight)"],
    ["same_flat","(by simpa only [eightIndex] using flat)"]
  ])put("caller."+id,has(caller.body,span));
  put("caller.i7_before_query",pos(caller.body,"have iSeven","have supplied"));
  put("caller.corridor_before_query",pos(caller.body,"have corridor","have supplied"));
  eq("caller.generic_call_count",caller.body.split("earlier_q_one_from_before_ports").length-1,1);
  eq("supply.generic_inputs",supply.generic.inputs,generic.args);eq("supply.caller_inputs",supply.u11_caller.inputs,caller.args);
  eq("supply.source",supply.source,sid);eq("supply.api",supply.api,H.ident(input.api));
  eq("supply.no_new_caller_premises",supply.u11_caller.new_caller_premises,0);
  eq("supply.root_match_source",supply.kappa0_caller_boundary.source,H.ident(input.root_kappa_source));
  eq("supply.no_kappa_derivation",supply.kappa0_caller_boundary.no_profile_derivation_in_this_module,true);
  const root=api.assessment_only_contracts.find(x=>x.name==="KappaZeroCountTwoEntryAt");
  for(const [i,span]of [
    "q (s - 6) = 1 ∧ r (s - 6) = 9",
    "carry r (s - 6) = 0 ∧ carry r (W - (s - 6)) = 1",
    "carry u (s - 6) = 1 ∧ carry v (s - 6) = 0",
    "carry u (W - (s - 6)) = 1 ∧ carry v (W - (s - 6)) = 0",
    "a (s - 7) = 1 + 9 * carry a (s - 6)",
    "carry a (L - (s - 7)) = carry a (s - 6)",
    "FlatNineAt P h p g (s - 5) ∧ q (s - 5) = 8"
  ].entries())put("reuse.exact_root_field."+i,has(root.body,span));
  eq("reuse.root_identity",reuse.root_caller_source,H.ident(input.root_kappa_source));
  eq("reuse.actual_profile_match",reuse.matched_root_profile,true);eq("reuse.not_new_theorem",reuse.status,"SOURCE_INSPECTED_NOT_YET_EXTRACTED");
  eq("reuse.extra_fields_count",reuse.exact_current_fields.length,5);eq("reuse.compact_missing_count",reuse.missing_from_compact_contract.length,4);
  eq("equations.source",equations.source,sid);eq("equations.step_count",equations.steps.length,7);
  eq("topics.count",topics.topics.length,32);eq("topics.source",topics.source,sid);
  eq("history.initial",history.initial_source,H.ident(input.initial_source));eq("history.selected",history.selected_source,sid);
  eq("history.prior_changes",history.old_sources_changed,0);
  put("scope.native_present",Object.prototype.hasOwnProperty.call(api.scope,"native"));eq("scope.native_numeric_zero",api.scope.native,0);
  for(const f of["host","provider","ref","enumeration"])eq("scope."+f,api.scope[f],0);
  for(const f of["new_count","new_exit","new_entry","profile_exclusion","original196_claim"])eq("scope."+f,api.scope[f],false);
  for(const[k,o]of[["supply",supply],["equations",equations],["reuse",reuse],["topics",topics],["history",history]]){
    put(k+".native_present",Object.prototype.hasOwnProperty.call(o,"native"));eq(k+".native",o.native,0);
  }
  put("source.no_unsupported_tactic",!/\bby_contra\b|\bsorry\b|\badmit\b|\baxiom\b|\bnative_decide\b|#eval/.test(P.scanLean(input.source)));
  eq("source.import",input.source.split("\n")[0],"import P196.Direct196Nongrowth.TwoEntryDirectFlatHighNineU11TwelveExclusion");
  eq("source.namespace",generic.namespace,"Direct196Nongrowth.TwoEntryEarlierQOnePortTransport");
  const failed=rows.filter(r=>!r.pass);
  return {schema:"p196.public_actual_port_extraction.check_report.v1",status:failed.length?"SOURCE_CHECK_FAILURE":"SOURCE_DATA_CHECKS_PASS_UNCOMPILED",selected_source:sid,total:rows.length,passed:rows.length-failed.length,failed:failed.length,failures:failed,records:rows,native:0,host:0,provider:0,ref:0};
}