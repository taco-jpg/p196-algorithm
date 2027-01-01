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
  eq("own.names",names,api.own_declarations.map(x=>x.name));eq("own.count",names.length,9);
  for(const d of api.own_declarations){
    const actual=P.apiDecl(source,d.name,sourceId.git_blob);
    for(const f of ["qualified","kind","header","binders","type","args","body","declaration"])eq("own."+d.name+"."+f,actual[f],d[f]);
  }
  eq("private.literal_count",api.literal_private_copies.length,5);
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
  eq("audit.public_counts",gen.public_counts,{assertions:3,arguments:47,complete_body_assertions:2,terminal_exact_rfl_subset:2});
  eq("audit.full_counts",gen.full_counts,{assertions:448,arguments:4458,complete_body_assertions:259,terminal_exact_rfl_subset:253});
  eq("audit.api_public_counts",api.counts.public,gen.public_counts);eq("audit.api_full_counts",api.counts.full,gen.full_counts);
  eq("audit.inverse_generator",inverse.audits.generator,H.ident(input.generator));
  eq("audit.inverse_parent",inverse.audits.parent_full,H.ident(input.parent_full));
  eq("audit.inverse_section",inverse.audits.own_section,H.ident(gen.section));
  eq("audit.inverse_parent_count",inverse.audits.literal_parent_assertions,445);eq("audit.inverse_added_count",inverse.audits.added_assertions,3);
  const inherited=A(input.parent_full,AP),own=A(input.public,AP),all=A(input.full,AP),expected=[...inherited,...own];
  eq("audit.inherited_count",inherited.length,445);eq("audit.own_count",own.length,3);eq("audit.total",all.length,448);
  for(let n=0;n<expected.length;n++)for(const f of["query","block","binders","type","proof","args"])eq("audit.literal."+n+"."+f,all[n][f],expected[n][f]);
  const fullMap=new Map(all.map(x=>[x.query,x]));eq("audit.unique",fullMap.size,all.length);
  eq("contracts.count",api.supplied_and_used_contracts.length,95);
  eq("contracts.parent_literal",api.supplied_and_used_contracts.slice(0,92),parentApi.supplied_and_used_contracts);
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
  const parent=P.apiDecl(input.parent_source,"high_nine_positive_r_excluded_from_older_history",H.ident(input.parent_source).git_blob);
  const endpoint=P.apiDecl(source,"high_nine_u11_zero_entrance_from_older_history",sourceId.git_blob);
  const data=P.apiDecl(source,"HighNineU11ZeroEntranceData",sourceId.git_blob);
  const profile=P.apiDecl(source,"HighNineU11ZeroEntranceAt",sourceId.git_blob);
  const actual=P.apiDecl(source,"actual_u11_zero_entrance",sourceId.git_blob);
  const exactInputs=["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"];
  eq("raw17.binders",endpoint.binders,parent.binders);eq("raw17.inputs",endpoint.args,exactInputs);
  eq("raw17.api_parent",api.original17.parent_declaration,parent);eq("raw17.api_child",api.original17.child_declaration,endpoint);
  put("raw17.whole_parent_first",endpoint.type.startsWith("("+parent.type+") ∧"));
  put("raw17.parent_called_once",(endpoint.body.match(/high_nine_positive_r_excluded_from_older_history/g)||[]).length===1);
  put("raw17.parent_record_first",endpoint.body.includes("refine ⟨retained, ?_⟩"));
  put("raw17.same_count_j",norm(endpoint.body).includes("retained.2 k positiveK before i highExit count positive bounded walk nine"));
  put("raw17.same_exit_data",endpoint.body.includes("refine ⟨sameExit, data, ?_⟩"));
  put("raw17.exact_three_guards",endpoint.body.includes("intro eleven sigmaZero rhoZero"));
  put("raw17.same_profile",norm(endpoint.body).includes("HighNineU11SigmaZeroData L W P J a r u v q h p g b c e f (i + 2 * count) count := data.1.1"));
  put("raw17.profile_applied",endpoint.body.includes("have profile := base.2 eleven sigmaZero"));
  put("raw17.actual_call",norm(endpoint.body).includes("(i + 2 * count) i k count old before highExit positive rfl sameExit walk profile rhoZero"));
  for(const f of["new_exit","new_count"])eq("raw17."+f,api.original17[f],false);
  eq("raw17.new_premises",api.original17.new_caller_premises,0);
  eq("pointwise.parent_and_guard",norm(data.body),
    "HighNinePositiveRExcludedData L W P J a r u v q h p g b c e f s count ∧ (u s = 11 → carry r (s + 1) = 0 → carry r s = 0 → count = 1 ∧ HighNineU11ZeroEntranceAt L W P a r u v q h p g s)");
  put("profile.old_first",profile.body.startsWith("HighNineU11SigmaZeroProfile L W P a r u v q h p g s ∧"));
  const expectedProfile=[
    "carry r s = 0 ∧ 6 ≤ s",
    "FlatNineAt P h p g (s - 3)",
    "q (s - 3) = 8 ∧ u (s - 3) = 16 ∧ v (s - 3) = 14",
    "carry u (s - 3) = 1 ∧ carry v (s - 3) = 0",
    "carry u (W - (s - 3)) = 1 ∧ carry v (W - (s - 3)) = 1",
    "a (s - 4) = 8 ∧ carry a (L - (s - 4)) = 0",
    "q (s - 4) = 1 ∧ u (s - 4) = 9 ∧ v (s - 4) = 0",
    "carry u (s - 4) = 1 ∧ carry v (s - 4) = 0",
    "carry u (W - (s - 4)) = 1 ∧ carry v (W - (s - 4)) = 0",
    "r (s - 4) = 9 ∧ carry r (s - 4) = 0",
    "carry r (W - (s - 4)) = 1",
    "a (s - 5) = 1 + 9 * carry a (s - 4)",
    "carry a (L - (s - 5)) = carry a (s - 4)"
  ];
  for(let n=0;n<expectedProfile.length;n++)put("profile.complete."+n,norm(profile.body).includes(expectedProfile[n]));
  eq("profile.argument_count",profile.arity,12);eq("data.argument_count",data.arity,18);eq("actual.argument_count",actual.arity,29);
  const carry=api.supplied_and_used_contracts.find(d=>d.name==="EightSeventeenCarryData");
  let depth=0,start=0,fields=[];
  for(let k=0;k<carry.body.length;k++){const c=carry.body[k];if("([{⟨".includes(c))depth++;if(")]}⟩".includes(c))depth--;if(c==="∧"&&depth===0){fields.push(carry.body.slice(start,k).trim());start=k+1;}}
  fields.push(carry.body.slice(start).trim());
  eq("original_G5.conjunct24",fields[24],"g 5 = 9");eq("original_G6.conjunct31",fields[31],"g 6 = 9");
  const pat=actual.body.match(/rcases gFixed with\s*⟨([^⟩]+)⟩/);put("original_G.pattern",!!pat);
  if(pat){const ps=pat[1].split(",").map(x=>x.trim());eq("original_G.pattern_count",ps.length,33);eq("original_G.G5",ps[24],"gFive");eq("original_G.G6",ps[31],"gSix");eq("original_G.rest",ps[32],"_");}
  const spans=[
    ["retained_profile","have retainedProfile := profile"],
    ["original_low","have low : GrowingCoupledLowExit W P q h p g (3 + k) := highExit.2.1"],
    ["low_actual_g","have gLow : g (3 + k) ≤ 4 := low.1.1.1"],
    ["fixed_original_history","have gFixed := old.1.1"],
    ["internal_sSix","have sSix : 6 ≤ s := by"],
    ["s4","by_cases sFour : s = 4"],
    ["s5","by_cases sFive : s = 5"],
    ["actual_j5","have jFive : 3 + k = 5 := by omega"],
    ["actual_j6","have jSix : 3 + k = 6 := by omega"],
    ["fixed_G5","simpa only [jFive, gFive] using gLow"],
    ["fixed_G6","simpa only [jSix, gSix] using gLow"],
    ["original_before","have earlierNine := before (s - 6) (by omega)"],
    ["before_index","have beforeIndex : 3 + (s - 6) = s - 3 := by omega"],
    ["actual_G9","have earlierGNine : g (s - 3) = 9 := earlierNine.1.1.1"],
    ["same_A","have aSelected := zeroA rhoZero"],
    ["same_System","rcases old.1.1.1 with"],
    ["same_RA_room","_positive, room"],
    ["z_next","have zNext : s - 3 + 1 = s - 2 := by omega"],
    ["z_prior","have zPrevious : s - 3 - 1 = s - 4 := by omega"],
    ["w_next","have wNext : s - 4 + 1 = s - 3 := by omega"],
    ["w_prior","have wPrevious : s - 4 - 1 = s - 5 := by omega"],
    ["actual_Az","have aZCell := actual_growing_cell L a (s - 3) aa endA (by omega) (by omega)"],
    ["actual_Aw_quotients","have aWQuotients := folded_carry_transition a L (s - 4) (by omega) aa.2.2.2.1"],
    ["actual_A8","have aEight : a (s - 4) = 8 ∧ carry a (L - (s - 4)) = 0 := by"],
    ["actual_Aw","have aWCell := actual_growing_cell L a (s - 4) aa endA (by omega) (by omega)"],
    ["actual_Aprior","have aPrior := folded_carry_transition a L (s - 5) (by omega) aa.2.2.2.1"],
    ["actual_R_lower","have rLower : 8 ≤ r (s - 4) := by"],
    ["prior_reflected_used","have actualPreviousBack := aPrior.2"],
    ["actual_H_current","have hCurrent := folded_carry_transition h P (s - 2) (by omega) ah.2.2.2.1"],
    ["actual_P_current","have pCurrent := folded_carry_transition p P (s - 2) (by omega) ap.2.2.2.1"],
    ["actual_H0_1","have hPorts : carry h (s - 2) = 0 ∧ carry h (P - (s - 2)) = 1 := by"],
    ["actual_P0_1","have pPorts : carry p (s - 2) = 0 ∧ carry p (P - (s - 2)) = 1 := by"],
    ["actual_Uz","have uCurrent := folded_carry_transition u W (s - 3) (by omega) au.2.2.2.1"],
    ["actual_Vz","have vCurrent := folded_carry_transition v W (s - 3) (by omega) av.2.2.2.1"],
    ["U_reflected1","have uBackOne : carry u (W - (s - 3)) = 1 := by"],
    ["V_reflected1","have vBackOne : carry v (W - (s - 3)) = 1 := by"],
    ["actual_Qz","have qCurrent := folded_carry_transition q W (s - 3) (by omega) aq.2.2.2.1"],
    ["Q_current0_0","have qPorts : carry q (s - 2) = 0 ∧ carry q (W - (s - 3)) = 0 := by"],
    ["actual_Qw","have qPrevious := folded_carry_transition q W (s - 4) (by omega) aq.2.2.2.1"],
    ["actual_Q_growing","have qEmitted := actual_growing_eq W q (s - 3) aq endQ (by omega) (by omega)"],
    ["H_lower8","have hLower : 8 ≤ h (s - 3) := by"],
    ["actual_Hz","have hCell := actual_ng_cell P h (s - 3) ah endH (by omega)"],
    ["actual_Pz","have pCell := actual_ng_cell P p (s - 3) ap endP (by omega)"],
    ["HP9","have hpEarlier : h (s - 3) = 9 ∧ p (s - 3) = 9 := by"],
    ["full_FlatNine","have previousFlat : FlatNineAt P h p g (s - 3) := by"],
    ["actual_NineBand","refine ⟨hpEarlier.1, hpEarlier.2, earlierNine.1.1, ?_, ?_, ?_, ?_⟩"],
    ["Q1_or10","have qModes : q (s - 4) = 1 ∨ q (s - 4) = 10 := by"],
    ["actual_Uw","have uEarlierCell := actual_ng_cell W u (s - 4) au endU (by omega)"],
    ["actual_Vw","have vEarlierCell := actual_ng_cell W v (s - 4) av endV (by omega)"],
    ["actual_Rw","have rCell := actual_ng_cell W r (s - 4) ar endR (by omega)"],
    ["same_R_outlets","rw [wNext, mapR (s - 4) (by omega), rZero, rBackOne] at rCell"],
    ["Q1_R_case","rw [one.2.1] at rCell"],
    ["Q10_R_case","rw [ten.2.1] at rCell"],
    ["same_A_output","rw [wState.2.1] at aWCell"],
    ["both_A_quotients","rcases aPrior with ⟨actualLow, actualBack⟩"],
    ["same_count1","have countOne : count = 1 := by"],
    ["core_positive_goal","apply Classical.byContradiction"],
    ["count_domain","have countTwo : 2 ≤ count := by omega"],
    ["original_walk","have earlier := walk (count - 2) (by omega)"],
    ["exact_walk_index","have earlierIndex : i + 2 * (count - 2) = s - 4 := by omega"],
    ["actual_walk_Q10","have qTen : q (s - 4) = 10 := earlier.1.2.2.2.1"],
    ["actual_Q1","have qOne : q (s - 4) = 1 := wState.1.1"],
    ["all_fields_returned","aEight, wState.1, wState.2, aEarlier"]
  ];
  for(const[id,span]of spans)put("actual_source."+id,norm(actual.body).includes(norm(span)));
  for(const[nameA,nameB]of[
    ["have sSix","have aZCell"],["have sSix","have aWQuotients"],["have sSix","have aPrior"],
    ["have earlierNine","have hCell"],["have aEight","have rLower"],["have rLower","have wState"],
    ["have qPorts","have qEmitted"],["have hLower","have hpEarlier"],["have hpEarlier","have qModes"],
    ["have wModes","have wState"],["have wState","have aEarlier"],["have countTwo","walk (count - 2)"]
  ])put("ordering."+nameA+"->"+nameB,actual.body.indexOf(nameA)>=0&&actual.body.indexOf(nameA)<actual.body.indexOf(nameB));
  const oldProfile=api.supplied_and_used_contracts.find(x=>x.name==="HighNineU11SigmaZeroProfile");
  put("old_profile.rho1_remains",norm(oldProfile.body).includes("carry r s = 1 ∧ r (s - 3) = 9"));
  put("old_profile.exceptional_next9",norm(oldProfile.body).includes("r (s + 1) + 5 * carry r s = 9"));
  put("old_profile.full_trueUV",norm(oldProfile.body).includes("TrueUVAt W u v q (s - 3)"));
  const walkContract=api.supplied_and_used_contracts.find(x=>x.name==="HighDirectFlatWalk");
  const stepContract=api.supplied_and_used_contracts.find(x=>x.name==="HighDirectFlatTwoStepData");
  const highContract=api.supplied_and_used_contracts.find(x=>x.name==="HighDirectFlatUVTenAt");
  eq("walk.full_contract",norm(walkContract.body),"∀ t, t < count → HighDirectFlatTwoStepData W P q h p g u v (i + 2 * t) j");
  put("walk.step_first_high",stepContract.body.startsWith("HighDirectFlatUVTenAt W P q h p g u v i ∧"));
  put("walk.high_Q10_projection",norm(highContract.body).startsWith("FlatNineAt P h p g i ∧ GrowingCoupledNineAt W P q h p g i ∧ H4CellsAt W P q h p g u v i ∧ q i = 10 ∧"));
  const sourceOpens=source.match(/^open .+$/gm)||[];
  for(const line of sourceOpens)put("namespace."+line,input.public.indexOf(line)<input.public.indexOf("example"));
  put("namespace.own_before_example",input.public.indexOf("open "+profile.namespace)<input.public.indexOf("example"));
  put("namespace.own_import",input.public.startsWith("import P196."+profile.namespace+"\n"));
  put("namespace.commands",sourceOpens.every(x=>/^open [A-Za-z][A-Za-z0-9_.]*(?: [A-Za-z][A-Za-z0-9_.]*)*$/.test(x)));
  const masked=P.scanLean(source);
  for(const [id,rx]of[["sorry",/\b(?:sorry|admit)\b/],["axiom",/^\s*axiom\b/m],["unsupported_by_contra",/\bby_contra\b/],["native_decide",/\bnative_decide\b/],["unsafe",/\bunsafe\b/],["Mathlib",/\bMathlib\b/],["reserved_prefix",/\b(?:have|let)\s+prefix\b/]])put("syntax_absence."+id,!rx.test(masked));
  put("source.only_parent_import",(source.match(/^import .+$/gm)||[]).join("\n")==="import P196.Direct196Nongrowth.TwoEntryDirectFlatHighNinePositiveRExclusion");
  for(const name of["s","i","k","count","old","before","highExit","positive","index","sameExit","walk","profile","rhoZero"])put("actual.bound."+name,actual.args.includes(name));
  const receipt=parse("parent_receipt"),decision=parse("parent_decision"),report=parse("parent_report"),routing=parse("parent_review_routing");
  eq("parent.source_receipt",receipt.selected_source,H.ident(input.parent_source));eq("parent.source_decision",decision.selected.source,H.ident(input.parent_source));
  eq("parent.report_identity",decision.verification.report,H.ident(input.parent_report));eq("parent.report_source",report.selected_source,H.ident(input.parent_source));
  eq("parent.report_count",report.total,7654);eq("parent.report_passed",report.passed,7654);eq("parent.report_failed",report.failed,0);
  eq("parent.receipt_complete",receipt.complete,api.construction.parent_complete);eq("parent.receipt_identity",H.ident(input.parent_receipt),api.construction.parent_receipt);
  eq("parent.pending_at_construction",api.construction.parent_peer_status,"PENDING_AGENT392_AT_CONSTRUCTION");
  eq("parent.routing_identity",api.construction.parent_review_routing,H.ident(input.parent_review_routing));eq("parent.routing_reviewer",routing.current_reviewer,"/root/w20_failure_triage");
  eq("parent.routing_history",routing.pending_at_construction_preserved,true);eq("parent.routing_source_unchanged",routing.source_audits_api_changed,false);
  eq("supply.source",supply.selected,sourceId);eq("supply.api",supply.api,H.ident(input.api));
  eq("supply.inputs",supply.raw17.exact_inputs,exactInputs);eq("supply.parent_first",supply.raw17.parent_first,true);
  eq("supply.guards",supply.guard.joint,["u s = 11","carry r (s + 1) = 0","carry r s = 0"]);
  for(const f of["fresh_row","fresh_exit","fresh_count","actual_wrapper","raw_FirstGReturn_PostReturn"])eq("supply."+f,supply.raw17[f],false);
  eq("supply.new_premises",supply.raw17.new_caller_premises,0);eq("supply.no_new_room",supply.room.new_room_premise,false);
  eq("supply.original_count",supply.same_count.new_count,false);
  eq("supply.count1_open",supply.remaining.count1_entry_open,true);eq("supply.rho1_open",supply.remaining.rho1_sigma0_regular_R4_open,true);eq("supply.sigma1_open",supply.remaining.sigma1_open,true);
  for(const f of["whole_high_Q9_exclusion","whole_U11_exclusion","rho_one_modified","sigma_one_modified","raw_FirstGReturn_PostReturn","new_actual_wrapper","new_entry_minimality","imported_Q18_equality","fixed_i","new_occurrence"])eq("scope."+f,api.scope[f],false);
  eq("scope.native",api.native,false);put("scope.peer_pending",api.independent_review.startsWith("PENDING"));
  eq("equations.selected",equations.source,sourceId);eq("equations.count",equations.equations.length,13);
  eq("equations.actual_guards",equations.actual_guards,supply.guard.joint);
  eq("topics.source",topics.source,sourceId);eq("topics.count",topics.topics.length,45);eq("topics.unique",new Set(topics.topics.map(x=>x.id)).size,45);
  for(const topic of topics.topics)eq("topics."+topic.id,topic.disposition,"SOURCE_INSPECTED_UNCOMPILED");
  put("history.native_field",Object.prototype.hasOwnProperty.call(history,"native"));eq("history.native_numeric0",history.native,0);
  eq("history.source_edits",history.source_changes_after_publication,0);eq("history.source",history.selected_source,sourceId);
  for(const f of["host","provider","ref","scalar_enumeration"])eq("history."+f,history[f],0);
  put("history.observer_retained",history.observations.some(x=>x.kind==="READ_ONLY_OWNER_LOOKUP"));
  const passed=records.filter(x=>x.pass).length;
  return {schema:"p196.replayable_source_data_report.v1",status:passed===records.length?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"CHANGES_REQUESTED_SOURCE_DATA",
    selected_source:sourceId,total:records.length,passed,failed:records.length-passed,records,mathematical_topics:topics.topics.length,
    execution:{cloud_javascript_source_data:true,lean:false,native:false,host:false,provider:false,ref:false,scalar_enumeration:false},
    qualification:"Exact whole identities, complete declarations/types/bodies, ordered audits, inverse reconstruction, and actual-history source joins. These are not Lean elaboration, an independent mathematical verdict, or native admission."};
}
