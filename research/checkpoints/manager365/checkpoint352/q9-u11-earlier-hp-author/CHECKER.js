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
  eq("audit.public_counts",gen.public_counts,{assertions:3,arguments:43,complete_body_assertions:2,terminal_exact_rfl_subset:2});
  eq("audit.full_counts",gen.full_counts,{assertions:451,arguments:4501,complete_body_assertions:261,terminal_exact_rfl_subset:255});
  eq("audit.api_public_counts",api.counts.public,gen.public_counts);eq("audit.api_full_counts",api.counts.full,gen.full_counts);
  eq("audit.inverse_generator",inverse.audits.generator,H.ident(input.generator));
  eq("audit.inverse_parent",inverse.audits.parent_full,H.ident(input.parent_full));
  eq("audit.inverse_section",inverse.audits.own_section,H.ident(gen.section));
  eq("audit.inverse_parent_count",inverse.audits.literal_parent_assertions,448);eq("audit.inverse_added_count",inverse.audits.added_assertions,3);
  const inherited=A(input.parent_full,AP),own=A(input.public,AP),all=A(input.full,AP),expected=[...inherited,...own];
  eq("audit.inherited_count",inherited.length,448);eq("audit.own_count",own.length,3);eq("audit.total",all.length,451);
  for(let n=0;n<expected.length;n++)for(const f of["query","block","binders","type","proof","args"])eq("audit.literal."+n+"."+f,all[n][f],expected[n][f]);
  const fullMap=new Map(all.map(x=>[x.query,x]));eq("audit.unique",fullMap.size,all.length);
  eq("contracts.count",api.supplied_and_used_contracts.length,98);
  eq("contracts.parent_literal",api.supplied_and_used_contracts.slice(0,95),parentApi.supplied_and_used_contracts);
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
  const parent=P.apiDecl(input.parent_source,"high_nine_u11_zero_entrance_from_older_history",H.ident(input.parent_source).git_blob);
  const endpoint=P.apiDecl(source,"high_nine_u11_earlier_q_one_from_older_history",sourceId.git_blob);
  const data=P.apiDecl(source,"HighNineU11EarlierQOneData",sourceId.git_blob);
  const profile=P.apiDecl(source,"HighNineU11EarlierQOneAt",sourceId.git_blob);
  const actual=P.apiDecl(source,"actual_u11_earlier_q_one",sourceId.git_blob);
  const exactInputs=["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"];
  eq("raw17.binders",endpoint.binders,parent.binders);eq("raw17.inputs",endpoint.args,exactInputs);
  eq("raw17.api_parent",api.original17.parent_declaration,parent);eq("raw17.api_child",api.original17.child_declaration,endpoint);
  put("raw17.whole_parent_first",endpoint.type.startsWith("("+parent.type+") ∧"));
  eq("raw17.parent_called_once",(endpoint.body.match(/high_nine_u11_zero_entrance_from_older_history/g)||[]).length,1);
  put("raw17.parent_record_first",endpoint.body.includes("refine ⟨retained, ?_⟩"));
  put("raw17.same_count_j",norm(endpoint.body).includes("retained.2 k positiveK before i highExit count positive bounded walk nine"));
  put("raw17.same_exit_data",endpoint.body.includes("refine ⟨sameExit, data, ?_⟩"));
  put("raw17.exact_guards",endpoint.body.includes("intro eleven sigmaZero rhoZero"));
  put("raw17.parent_count_and_profile",norm(endpoint.body).includes("obtain ⟨countOne, profile⟩ := data.2 eleven sigmaZero rhoZero"));
  put("raw17.actual_call",norm(endpoint.body).includes("(i + 2 * count) i k count old before highExit countOne rfl sameExit profile"));
  put("raw17.original_i_passed",norm(endpoint.type).includes("HighNineU11EarlierQOneData L W P J a r u v q h p g b c e f i (i + 2 * count) count"));
  for(const f of["new_exit","new_count","new_entry"])eq("raw17."+f,api.original17[f],false);
  eq("raw17.new_premises",api.original17.new_caller_premises,0);
  eq("pointwise.parent_and_guard",norm(data.body),
    "HighNineU11ZeroEntranceData L W P J a r u v q h p g b c e f s count ∧ (u s = 11 → carry r (s + 1) = 0 → carry r s = 0 → count = 1 ∧ 7 ≤ i ∧ HighNineU11EarlierQOneAt W P q h p g (s - 4))");
  eq("profile.arguments",profile.args,["W","P","q","h","p","g","w"]);eq("data.argument_count",data.arity,19);eq("actual.argument_count",actual.arity,27);
  const expectedProfile=[
    "GrowingCoupledNineAt W P q h p g w ∧ q w = 1",
    "carry h (w + 1) = 0 ∧ carry h (P - (w + 1)) = 1",
    "carry p (w + 1) = 0 ∧ carry p (P - (w + 1)) = 1",
    "h w = 4 ∧ p w = 9",
    "carry h w = 0 ∧ carry h (P - w) = 0",
    "carry p w = 0 ∧ carry p (P - w) = 1",
    "q (w - 1) = 3 ∨ q (w - 1) = 12",
    "h w = 9 ∧ p w = 9",
    "carry h w = 0 ∧ carry h (P - w) = 1",
    "FlatNineAt P h p g w",
    "q (w - 1) = 8 ∨ q (w - 1) = 17"
  ];
  for(let n=0;n<expectedProfile.length;n++)put("profile.complete."+n,norm(profile.body).includes(expectedProfile[n]));
  put("profile.no_H1_survivor",!norm(profile.body).includes("h w = 1 ∧"));
  function topFields(body){let depth=0,start=0,fs=[];for(let k=0;k<body.length;k++){const c=body[k];if("([{⟨".includes(c))depth++;if(")]}⟩".includes(c))depth--;if(c==="∧"&&depth===0){fs.push(body.slice(start,k).trim());start=k+1;}}fs.push(body.slice(start).trim());return fs;}
  const ports=api.supplied_and_used_contracts.find(x=>x.name==="EightEntryPorts"),carry=api.supplied_and_used_contracts.find(x=>x.name==="EightSeventeenCarryData");
  const pf=topFields(ports.body),cf=topFields(carry.body);
  eq("ports.fields",pf.length,24);eq("ports.Q4",pf[8],"q 4 = 8");eq("ports.U5ordinary",pf[18],"carry u 5 = 0");
  eq("carry.fields",cf.length,37);put("carry.Q6both",norm(cf[36]).startsWith("((q 6 = 8 ∧")&&norm(cf[36]).includes("(q 6 = 17 ∧"));
  const pp=actual.body.match(/rcases ports with\s*⟨([^⟩]+)⟩/),cp=actual.body.match(/rcases fixed with\s*⟨([^⟩]+)⟩/);
  put("ports.pattern",!!pp);put("carry.pattern",!!cp);
  if(pp){const fs=pp[1].split(",").map(x=>x.trim());eq("ports.pattern_count",fs.length,20);eq("ports.pattern_Q4",fs[8],"qFour");eq("ports.pattern_U5",fs[18],"uFiveZero");eq("ports.pattern_tail",fs[19],"_");}
  if(cp){const fs=cp[1].split(",").map(x=>x.trim());eq("carry.pattern_count",fs.length,37);eq("carry.pattern_Q6",fs[36],"qSixModes");}
  const spans=[
    ["parent_Profile","(profile : HighNineU11ZeroEntranceAt L W P a r u v q h p g s)"],
    ["actual_Q1","have qOne : q (s - 4) = 1 := wUV.1"],
    ["actual_Q8","have qEight : q (s - 3) = 8 := zUV.1"],
    ["same_RA_room","_positive, room"],
    ["same_system","have system := old.1.1.1"],
    ["same_q6_modes","have qSix : q 6 = 8 ∨ q 6 = 17 := by"],
    ["high_entry","have entry := highExit.1"],
    ["iFour","have iFour : 4 ≤ i := by omega"],
    ["iSeven","have iSeven : 7 ≤ i := by"],
    ["exclude_i4","by_cases atFour : i = 4"],
    ["actual_Q10_at4","rw [atFour] at qTenI"],
    ["exclude_i5","by_cases atFive : i = 5"],
    ["actual_U_at5","rw [atFive] at uOrdinaryI"],
    ["exclude_i6","by_cases atSix : i = 6"],
    ["actual_Q10_at6","rw [atSix] at qTenI"],
    ["sNine","have sNine : 9 ≤ s := by omega"],
    ["before_w","have atW := before (i - 5) (by omega)"],
    ["before_w_index","have beforeW : 3 + (i - 5) = s - 4 := by omega"],
    ["gW9","have gW : g (s - 4) = 9 := atW.1.1.1"],
    ["before_n","have atN := before (i - 6) (by omega)"],
    ["before_n_index","have beforeN : 3 + (i - 6) = s - 5 := by omega"],
    ["gN9","have gN : g (s - 5) = 9 := atN.1.1.1"],
    ["actual_H_z","have hZ := folded_carry_transition h P (s - 3) (by omega) ah.2.2.2.1"],
    ["actual_P_z","have pZ := folded_carry_transition p P (s - 3) (by omega) ap.2.2.2.1"],
    ["H_z_ports","have hZPorts : carry h (s - 3) = 0 ∧ carry h (P - (s - 3)) = 1 := by"],
    ["P_z_ports","have pZPorts : carry p (s - 3) = 0 ∧ carry p (P - (s - 3)) = 1 := by"],
    ["actual_H_w","have hWCell := actual_ng_cell P h (s - 4) ah endH (by omega)"],
    ["actual_P_w","have pWCell := actual_ng_cell P p (s - 4) ap endP (by omega)"],
    ["actual_Q_z","have qZ := folded_carry_transition q W (s - 3) (by omega) aq.2.2.2.1"],
    ["actual_Q_w","have qW := folded_carry_transition q W (s - 4) (by omega) aq.2.2.2.1"],
    ["Q_w_ports","have qWPorts : carry q (s - 3) = 0 ∧ carry q (W - (s - 4)) = 0 := by"],
    ["Q_n_quotients","have qPrior := folded_carry_transition q W (s - 5) (by omega) aq.2.2.2.1"],
    ["Q_w_growing","have qWEmitted := actual_growing_eq W q (s - 4) aq endQ (by omega) (by omega)"],
    ["Q_n_bound","have qNBit := qBits (s - 5) (by omega)"],
    ["three_cases","rcases hpModes with one | four | nine"],
    ["actual_Q0","have qNZero : q (s - 5) = 0 := by"],
    ["Q0_H1","rw [one.1] at qWEmitted"],
    ["Q0_both_quotients","rcases qPrior with ⟨actualLow, actualBack⟩"],
    ["Q0_ports","have qNPorts : carry q (s - 4) = 0 ∧ carry q (W - (s - 5)) = 0 := by"],
    ["actual_H_n","have hNCell := actual_ng_cell P h (s - 5) ah endH (by omega)"],
    ["actual_P_n","have pNCell := actual_ng_cell P p (s - 5) ap endP (by omega)"],
    ["same_H_bits","rw [nNext, mapH (s - 5) (by omega), one.2.2.1, one.2.2.2.1] at hNCell"],
    ["same_P_bits","one.2.2.2.2.1, one.2.2.2.2.2] at pNCell"],
    ["actual_H12","have requiredH : h (s - 5) = 12 := by"],
    ["actual_Q_d","have qEarlier := folded_carry_transition q W (s - 6) (by omega) aq.2.2.2.1"],
    ["same_Q_outer","rw [dNext, dQReflected, qNPorts.2] at qEarlier"],
    ["actual_Q_n_growing","have qNEmitted := actual_growing_eq W q (s - 5) aq endQ (by omega) (by omega)"],
    ["same_Q0_ports","qNPorts.1, qNPorts.2] at qNEmitted"],
    ["actual_upper10","have upperH : h (s - 5) ≤ 10 := by"],
    ["actual_quotient_used","have actualPreviousBack := qEarlier.2"],
    ["H4_Q","have priorQ : q (s - 5) = 3 ∨ q (s - 5) = 12 := by"],
    ["H9_Q","have priorQ : q (s - 5) = 8 ∨ q (s - 5) = 17 := by"],
    ["true_FlatNine","have actualFlat : FlatNineAt P h p g (s - 4) := by"],
    ["full_NineBand","refine ⟨nine.1, nine.2.1, atW.1.1, ?_, ?_, ?_, ?_⟩"],
    ["result_full_record","refine ⟨iSeven, atW, qOne, ?_, ?_, ?_, ?_, ?_⟩"],
    ["exact_previous_index","simpa only [wPrevious] using surviving"]
  ];
  for(const[id,span]of spans)put("actual_source."+id,norm(actual.declaration).includes(norm(span)));
  for(const[a,b]of[
    ["have iSeven","before (i - 5)"],["have iSeven","before (i - 6)"],
    ["have sNine","have qEarlier"],["have atW","have hWCell"],["have atN","have hNCell"],
    ["have hZPorts","have hWCell"],["have pZPorts","have pWCell"],["have qWPorts","have qWEmitted"],
    ["have qNZero","have qNPorts"],["have qNPorts","have qNEmitted"],["have requiredH","have upperH"]
  ])put("ordering."+a+"->"+b,actual.body.indexOf(a)>=0&&actual.body.indexOf(a)<actual.body.indexOf(b));
  const opens=source.match(/^open .+$/gm)||[];
  for(const line of opens)put("namespace."+line,input.public.indexOf(line)<input.public.indexOf("example"));
  put("namespace.own",input.public.indexOf("open "+profile.namespace)<input.public.indexOf("example"));
  put("namespace.import",input.public.startsWith("import P196."+profile.namespace+"\n"));
  put("namespace.commands",opens.every(x=>/^open [A-Za-z][A-Za-z0-9_.]*(?: [A-Za-z][A-Za-z0-9_.]*)*$/.test(x)));
  const masked=P.scanLean(source);
  for(const[id,rx]of[["sorry",/\b(?:sorry|admit)\b/],["axiom",/^\s*axiom\b/m],["by_contra",/\bby_contra\b/],["native_decide",/\bnative_decide\b/],["unsafe",/\bunsafe\b/],["Mathlib",/\bMathlib\b/],["reserved_prefix",/\b(?:have|let)\s+prefix\b/]])put("syntax_absence."+id,!rx.test(masked));
  eq("source.imports",(source.match(/^import .+$/gm)||[]).join("\n"),"import P196.Direct196Nongrowth.TwoEntryDirectFlatHighNineU11ZeroEntrance");
  for(const name of["s","i","k","count","old","before","highExit","countOne","index","sameExit","profile"])put("actual.bound."+name,actual.args.includes(name));
  const receipt=parse("parent_receipt"),decision=parse("parent_decision"),report=parse("parent_report"),binding=parse("later_parent_binding");
  eq("parent.receipt_source",receipt.selected_source,H.ident(input.parent_source));eq("parent.decision_source",decision.selected.source,H.ident(input.parent_source));
  eq("parent.report_identity",decision.verification.report,H.ident(input.parent_report));eq("parent.report_source",report.selected_source,H.ident(input.parent_source));
  eq("parent.report_count",report.total,4471);eq("parent.report_passed",report.passed,4471);eq("parent.report_failed",report.failed,0);
  eq("parent.complete_reference",receipt.complete,api.construction.parent_complete);eq("parent.receipt_reference",H.ident(input.parent_receipt),api.construction.parent_receipt);
  eq("parent.pending",api.construction.parent_peer_status,"PENDING_AGENT392_AT_CONSTRUCTION");
  eq("binding.identity",api.construction.later_grandparent_binding,H.ident(input.later_parent_binding));
  eq("binding.child_source",binding.historical_child.source,H.ident(input.parent_source));
  eq("binding.child_unchanged",binding.historical_child_changed,false);eq("binding.pending_history",binding.historical_parent_pending_marker_changed,false);
  eq("binding.peer_decision",binding.later_ffcca_peer.decision,H.ident(input.grandparent_peer_decision));
  eq("binding.peer_receipt",binding.later_ffcca_peer.receipt,H.ident(input.grandparent_peer_receipt));
  const gd=parse("grandparent_peer_decision"),gr=parse("grandparent_peer_receipt");
  eq("grandparent.peer_source",gd.selected.source,binding.later_ffcca_peer.source);eq("grandparent.peer_complete",gr.complete,binding.later_ffcca_peer.complete);
  eq("grandparent.peer_checks",binding.later_ffcca_peer.independent_comparisons,6485);eq("grandparent.unchanged",binding.later_ffcca_peer.source_audits_api_unchanged,true);
  put("grandparent.status",gd.status==="PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");eq("grandparent.native",binding.native,false);
  eq("supply.source",supply.selected,sourceId);eq("supply.api",supply.api,H.ident(input.api));eq("supply.inputs",supply.raw17.exact_inputs,exactInputs);
  eq("supply.parent_first",supply.raw17.parent_first,true);eq("supply.guards",supply.guard.joint,["u s = 11","carry r (s + 1) = 0","carry r s = 0"]);
  for(const f of["fresh_row","fresh_exit","fresh_count","actual_wrapper","raw_FirstGReturn_PostReturn"])eq("supply."+f,supply.raw17[f],false);
  eq("supply.no_new_premises",supply.raw17.new_caller_premises,0);eq("supply.entry_bound",supply.entry_bound.new_caller_bound,false);eq("supply.room",supply.maps.new_room_premise,false);
  eq("supply.same_count",supply.same_count.new_count,false);eq("supply.same_entry",supply.same_count.new_entry,false);eq("supply.same_exit",supply.before.selected_exit_unchanged,true);
  for(const f of["count1_open","both_A1_10","H4_P9_open","H9_P9_open","rho1_sigma0_regular_R4_open","sigma1_open"])eq("remaining."+f,supply.remaining[f],true);
  for(const f of["whole_high_Q9_exclusion","whole_U11_exclusion","count1_excluded","rho_one_modified","sigma_one_modified","raw_FirstGReturn_PostReturn","new_actual_wrapper","new_entry_minimality","imported_Q18_equality","fixed_i","new_occurrence"])eq("scope."+f,api.scope[f],false);
  eq("scope.A_choices",api.scope.both_A1_10_retained,true);eq("scope.native",api.native,false);
  eq("equations.source",equations.source,sourceId);eq("equations.count",equations.equations.length,10);eq("equations.guards",equations.actual_guards,supply.guard.joint);
  eq("topics.source",topics.source,sourceId);eq("topics.count",topics.topics.length,42);eq("topics.unique",new Set(topics.topics.map(x=>x.id)).size,42);
  for(const topic of topics.topics)eq("topics."+topic.id,topic.disposition,"SOURCE_INSPECTED_UNCOMPILED");
  put("history.native_field",Object.prototype.hasOwnProperty.call(history,"native"));eq("history.native_numeric0",history.native,0);
  eq("history.source_edits",history.source_changes_after_publication,0);eq("history.source",history.selected_source,sourceId);
  for(const f of["host","provider","ref","scalar_enumeration"])eq("history."+f,history[f],0);
  const passed=records.filter(x=>x.pass).length;
  return{schema:"p196.replayable_source_data_report.v1",status:passed===records.length?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"CHANGES_REQUESTED_SOURCE_DATA",selected_source:sourceId,total:records.length,passed,failed:records.length-passed,records,mathematical_topics:topics.topics.length,
    execution:{cloud_javascript_source_data:true,lean:false,native:false,host:false,provider:false,ref:false,scalar_enumeration:false},
    qualification:"Exact identities, full source/API/body assertions, ordered audit, inverse, and actual chronology/cut source joins; not Lean elaboration, an independent mathematical verdict or native admission."};
}
