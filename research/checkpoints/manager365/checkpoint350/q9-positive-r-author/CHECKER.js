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
  const amendment=parse("label_amendment"),binding=parse("parent_peer_binding");
  eq("selected.source",api.selected.source,sourceId);eq("selected.public",api.selected.public_audit,H.ident(input.public));
  eq("selected.full",api.selected.full_audit,H.ident(input.full));eq("manifest.selected",manifest.selected_source,sourceId);
  const names=[...P.scanLean(source).matchAll(/^(?:private )?(?:noncomputable )?(?:def|theorem|abbrev|lemma)\s+([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
  eq("own.names",names,api.own_declarations.map(x=>x.name));eq("own.count",names.length,18);
  for(const d of api.own_declarations){
    const actual=P.apiDecl(source,d.name,sourceId.git_blob);
    for(const f of ["qualified","kind","header","binders","type","args","body","declaration"])eq("own."+d.name+"."+f,actual[f],d[f]);
  }
  eq("private.literal_count",api.literal_private_copies.length,12);
  for(const copy of api.literal_private_copies){
    const owner=byPin[copy.owner.git_blob];put("copy."+copy.name+".owner",typeof owner==="string");
    if(typeof owner!=="string")continue;
    eq("copy."+copy.name+".owner_identity",H.ident(owner),copy.owner);
    const donor=P.apiDecl(owner,copy.name,copy.owner.git_blob),selected=P.apiDecl(source,copy.name,sourceId.git_blob);
    eq("copy."+copy.name+".exact",selected.declaration,donor.declaration);
    eq("copy."+copy.name+".record",copy.declaration,donor.declaration);
    eq("copy."+copy.name+".identity",H.ident(copy.declaration),copy.identity);
  }
  const scalarNames=["GCell","quotient_pair_off_nine","zero_after_eighteen","zero_eight_ten_fourteen_impossible","zero_then_eighteen_profile","after_eight_ten_four_profile"];
  eq("root_scalar.literal_names",supply.root_scalar_binding.literal_helpers.map(x=>x.name),scalarNames);
  for(const row of supply.root_scalar_binding.literal_helpers){
    const d=P.apiDecl(input.root_scalar,row.name,H.ident(input.root_scalar).git_blob);
    eq("root_scalar.helper_identity."+row.name,H.ident(d.declaration),row.identity);
    eq("root_scalar.selected_copy."+row.name,d.declaration,P.apiDecl(source,row.name,sourceId.git_blob).declaration);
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
  eq("amendment.record",inverse.proof_label_amendment,amendment);
  eq("amendment.before",amendment.before,H.ident(input.predecessor_source));eq("amendment.after",amendment.after,sourceId);
  eq("amendment.spans",amendment.spans.length,2);
  let amended=input.predecessor_source;
  for(const[n,span]of amendment.spans.entries()){eq("amendment.forward_count."+n,amended.split(span.before).length-1,1);amended=amended.replace(span.before,()=>span.after);}
  eq("amendment.forward",amended,source);let unamended=source;
  for(const[n,span]of[...amendment.spans].reverse().entries()){eq("amendment.reverse_count."+n,unamended.split(span.after).length-1,1);unamended=unamended.replace(span.after,()=>span.before);}
  eq("amendment.reverse",unamended,input.predecessor_source);
  for(const name of names){
    const before=P.apiDecl(input.predecessor_source,name,amendment.before.git_blob),after=P.apiDecl(source,name,sourceId.git_blob);
    for(const f of ["header","binders","type","args"])eq("amendment.type."+name+"."+f,before[f],after[f]);
    if(after.kind==="def")eq("amendment.definition."+name,before.body,after.body);
    if(name!=="actual_positive_r_history")eq("amendment.other_declaration."+name,before.declaration,after.declaration);
  }
  for(const re of [/^import .+$/gm,/^set_option .+$/gm,/^#print axioms .+$/gm])eq("amendment.commands."+re.toString(),input.predecessor_source.match(re),source.match(re));
  eq("amendment.observed_failure",amendment.observed_compiler_failure,false);eq("amendment.native",amendment.native,false);
  const gen=Function("return "+input.generator)()({helper:input.helper,parser_carrier:input.parser_carrier,source,parent_full:input.parent_full});
  eq("audit.public_regenerated",gen.publicBody,input.public);eq("audit.full_regenerated",gen.fullBody,input.full);
  eq("audit.public_counts",gen.public_counts,{assertions:3,arguments:47,complete_body_assertions:2,terminal_exact_rfl_subset:2});
  eq("audit.full_counts",gen.full_counts,{assertions:443,arguments:4376,complete_body_assertions:256,terminal_exact_rfl_subset:250});
  eq("audit.api_public_counts",api.counts.public,gen.public_counts);eq("audit.api_full_counts",api.counts.full,gen.full_counts);
  eq("audit.inverse_generator",inverse.audits.generator,H.ident(input.generator));
  eq("audit.inverse_parent",inverse.audits.parent_full,H.ident(input.parent_full));
  eq("audit.inverse_section",inverse.audits.own_section,H.ident(gen.section));
  eq("audit.inverse_parent_count",inverse.audits.literal_parent_assertions,440);eq("audit.inverse_added_count",inverse.audits.added_assertions,3);
  const inherited=A(input.parent_full,AP),own=A(input.public,AP),all=A(input.full,AP),expected=[...inherited,...own];
  eq("audit.inherited_count",inherited.length,440);eq("audit.own_count",own.length,3);eq("audit.total",all.length,443);
  for(let n=0;n<expected.length;n++)for(const f of["query","block","binders","type","proof","args"])eq("audit.literal."+n+"."+f,all[n][f],expected[n][f]);
  const fullMap=new Map(all.map(x=>[x.query,x]));eq("audit.unique",fullMap.size,all.length);
  eq("contracts.count",api.supplied_and_used_contracts.length,86);
  eq("contracts.parent_literal",api.supplied_and_used_contracts.slice(0,83),parentApi.supplied_and_used_contracts);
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
  const parent=P.apiDecl(input.parent_source,"high_nine_u11_sigma_zero_from_older_history",H.ident(input.parent_source).git_blob);
  const endpoint=P.apiDecl(source,"high_nine_positive_r_from_older_history",sourceId.git_blob),profile=P.apiDecl(source,"HighNinePositiveRAt",sourceId.git_blob);
  const data=P.apiDecl(source,"HighNinePositiveRHistoryData",sourceId.git_blob),actual=P.apiDecl(source,"actual_positive_r_history",sourceId.git_blob);
  const earlier=P.apiDecl(source,"earlier_high_one_ten_a_impossible",sourceId.git_blob),countProof=P.apiDecl(source,"actual_positive_r_count_one",sourceId.git_blob);
  const exactInputs=["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"];
  eq("raw17.binders",endpoint.binders,parent.binders);eq("raw17.inputs",endpoint.args,exactInputs);
  eq("raw17.api_parent",api.original17.parent_declaration,parent);eq("raw17.api_child",api.original17.child_declaration,endpoint);
  put("raw17.whole_parent_first",endpoint.type.startsWith("("+parent.type+") ∧"));
  put("raw17.parent_record_first",endpoint.body.includes("refine ⟨retained, ?_⟩"));
  put("raw17.same_count_j",norm(endpoint.body).includes("retained.2 k positiveK before i highExit count positive bounded walk nine"));
  put("raw17.same_exit_data",endpoint.body.includes("refine ⟨sameExit, data, ?_⟩"));
  eq("raw17.new_premises",api.original17.new_caller_premises,0);eq("raw17.new_exit",api.original17.new_exit,false);eq("raw17.new_count",api.original17.new_count,false);
  eq("pointwise.whole_parent_and_guard",norm(data.body),"HighNineU11SigmaZeroData L W P J a r u v q h p g b c e f s count ∧ (u s = 1 → r s = 10 → count = 1 ∧ HighNinePositiveRAt L W P a r u v q h p g s)");
  eq("profile.inputs",profile.args,["L","W","P","a","r","u","v","q","h","p","g","s"]);
  const spans=[
    ["same_system","rcases old.1.1.1 with"],["same_context","rcases context with ⟨widthQ, aq, endQ, mapQ, _coupled⟩"],
    ["rho_bound","carry_bounded r W ar.2.2.1 s (by omega)"],
    ["U1_guard","(one : u s = 1) (ten : r s = 10)"],
    ["U11_preserved","have eleven : u s = 11 := second.2.1"],
    ["sigma_from_R10","have sigmaOne : carry r (s + 1) = 1 := by omega"],
    ["Rprev_inlet","have rOrdinaryZero : carry r (s - 1) = 0 := by omega"],
    ["actual_U_inlet","have uIn : carry u (s - 1) = 0"],
    ["last_U1","have uEarly : u (s - 2) = 1"],["last_V4","have vEarly : v (s - 2) = 4"],
    ["last_reflected_U0","have uEarlyBack : carry u (W - (s - 2)) = 0"],
    ["last_reflected_V0","have vEarlyBack : carry v (W - (s - 2)) = 0"],
    ["R_t_actual","actual_ng_cell W r (s - 2) ar endR (by omega)"],
    ["R_t_full","r (s - 2) = 0 ∧ carry r (s - 2) + carry r s = 1 ∧ carry r (W - (s - 2)) = 0"],
    ["UV_previous_actual","actual_high_ten_previous_uv W P u v q h p g (s - 2) widthQ au av aq endU endV endQ mapU mapV mapQ retainedLast (by omega) (by omega) uEarlyBack vEarlyBack"],
    ["R_z_actual","actual_ng_cell W r (s - 3) ar endR (by omega)"],
    ["R_z_full","r (s - 3) + 10 * carry r s = 18 ∧ carry r (s - 3) = 1 ∧ carry r (W - (s - 3)) + carry r s = 1"],
    ["A_t","actual_growing_cell L a (s - 2) aa endA (by omega) (by omega)"],
    ["A_prev","actual_growing_cell L a (s - 1) aa endA (by omega) (by omega)"],
    ["A_now","actual_growing_cell L a s aa endA (by omega) (by omega)"],
    ["A_next","actual_growing_cell L a (s + 1) aa endA (by omega) room"],
    ["both_prior_quotients","folded_carry_transition a L (s - 3) (by omega) aa.2.2.2.1"],
    ["rho0_true_prior","actual_prior_digit_bounds L W a r (s - 2) widthA aa endA mapA (by omega) (by omega)"],
    ["rho0_scalar_actual_args","aZero eight aTen fourteen aCap aBit aQuotients.1 aQuotients.2 prior.1"],
    ["rho1_scalar_actual_args","aZero eighteen aCap aBit aQuotients.1 aQuotients.2"],
    ["A_later_actual_args","tenAfterEight fourAfterTen"],
    ["A_z_actual","actual_growing_cell L a (s - 3) aa endA (by omega) (by omega)"],
    ["A_w_quotients","folded_carry_transition a L (s - 4) (by omega) aa.2.2.2.1"],
    ["A_w_relation","a (s - 4) + carry a (s - 3) = 7 + 10 * carry a (L - (s - 4))"],
    ["A_w_notNine","have notNine : a (s - 4) ≠ 9 := by omega"],
    ["A_w_same_quotients","earlierCap earlierBit (by omega) notNine earlierQuotients.1 earlierQuotients.2"],
    ["entry_H9","have hStart : h i = 9 := highExit.1.1.1"],
    ["entry_H0","have hZero : h 0 = 3 := ports.1"],["entry_H1","have hOne : h 1 = 4 := ports.2.1"],
    ["internal_iTwo","have startAtLeastTwo : 2 ≤ i := by"],["internal_sFour","have four : 4 ≤ i + 2 * count := by omega"],
    ["RA_from_same_record","rhoOneData.1.1.1.1.1.1.1"],
    ["last_legal","have last := walk (count - 1) (by omega)"],
    ["last_exact_index","i + 2 * (count - 1) = i + 2 * count - 2"],
    ["actual_selected_profile","(i + 2 * count) old ra last.1 four one ten"],
    ["same_count_proof","(i + 2 * count) i (3 + k) count old positive startAtLeastTwo rfl walk profile"],
    ["count_at_least_two","have two : 2 ≤ count := by omega"],
    ["earlier_legal","have earlier := walk (count - 2) (by omega)"],
    ["earlier_index","i + 2 * (count - 2) = s - 4"],
    ["earlier_actual_UV","rw [wNext, uEarlier.2.1, uEarlier.2.2] at uValue"],
    ["earlier_R_next_actual","rw [wNext, mapR (s - 4) (by omega), one, rEarlier.2.1, rEarlier.2.2] at rCell"],
    ["earlier_R_full","r (s - 4) = 10 ∧ carry r (s - 4) = 1 ∧ carry r (W - (s - 4)) = 1"],
    ["earlier_same_A","simpa only [wNext] using earlierA"],
    ["earlier_actual_adapter","(s - 4) old savedHigh (by omega) (by omega) uBack vBack rHere aHere"],
    ["actual_adapter_positive","(positive : 2 ≤ w) (room : w + 1 < L)"],
    ["adapter_A_map","rw [mapA w (by omega), rHere.1, aHere.1, aHere.2] at aCell"],
    ["adapter_both_quotients","have previousLow := aPrevious.1 have previousBack := aPrevious.2"],
    ["adapter_A_previous","a (w - 1) = 3 + 9 * carry a w"],
    ["adapter_UV_actual","widthQ au av aq endU endV endQ mapU mapV mapQ start (by omega) (by omega) uBack vBack"],
    ["adapter_R_previous","rw [previousNext, mapR (w - 1) (by omega), uPrevious.1, rHere.2.1, rHere.2.2] at rPreviousCell"],
    ["adapter_R18","r (w - 1) = 18 ∧ carry r (w - 1) = 0"],
    ["adapter_prior_actual","actual_prior_digit_bounds L W a r w widthA aa endA mapA positive room"],
    ["adapter_contradiction","rw [rEarlier.1, aEarlier.1] at prior omega"]
  ];
  for(const[id,span]of spans)put("actual_source."+id,norm(source).includes(norm(span)));
  const profileSpans=[
    "HighNineRAData L W P a r u v q h p g s","HighDirectFlatUVTenAt W P q h p g u v (s - 2) ∧ 4 ≤ s",
    "u s = 1 ∧ r s = 10 ∧ carry r (s + 1) = 1 ∧ carry r s = 1",
    "u (s - 2) = 1 ∧ v (s - 2) = 4","carry u (W - (s - 2)) = 0 ∧ carry v (W - (s - 2)) = 0",
    "r (s - 2) = 0 ∧ carry r (s - 2) = 0 ∧ carry r (W - (s - 2)) = 0",
    "u (s - 3) = 17 ∧ carry u (s - 3) = 0 ∧ carry v (s - 3) = 0",
    "r (s - 3) = 8 ∧ carry r (s - 3) = 1 ∧ carry r (W - (s - 3)) = 0",
    "r (s - 1) = 18 ∧ r (s + 1) = 4 ∧ carry r (s - 1) = 0",
    "carry r (W - (s - 1)) = 1 ∧ carry r (W - s) = 1",
    "carry r (W - (s + 1)) = 0 ∧ carry r (s + 2) = 0 ∧ carry r (W - (s + 2)) = 1",
    "a (s - 3) = 10 ∧ a (s - 2) = 9 ∧ a (s - 1) = 8",
    "carry a (s - 2) = 1 ∧ carry a (s - 1) = 1 ∧ carry a s = 0",
    "carry a (L - (s - 3)) = 1 ∧ carry a (L - (s - 2)) = 0 ∧ carry a (L - (s - 1)) = 0",
    "a (s - 4) = 7 + 9 * carry a (s - 3) ∧ carry a (L - (s - 4)) = carry a (s - 3)",
    "a s = 2 + 9 * carry a (s + 1) ∧ carry a (L - s) = carry a (s + 1)",
    "a (s + 1) = 2 + 9 * carry a (s + 2) ∧ carry a (L - (s + 1)) = carry a (s + 2)"
  ];
  for(const[n,span]of profileSpans.entries())put("public_profile."+n,norm(profile.body).includes(norm(span)));
  const ordered=(id,body,left,right)=>put("ordering."+id,body.indexOf(left)>=0&&body.indexOf(right)>body.indexOf(left));
  ordered("internal_room_before_last",endpoint.body,"have four","have last := walk");
  ordered("last_rewrite_before_profile",endpoint.body,"rw [lastIndex] at last","have profile :=");
  ordered("actual_RA_room_before_maps",actual.body,"_positive, room","have rCell");
  ordered("actual_last_before_preceding",actual.body,"have uEarlyBack","have previousUV");
  ordered("actual_quotients_before_scalar",actual.body,"have aQuotients","have rhoOne");
  ordered("actual_rho1_before_A",actual.body,"have rhoOne","have three :=");
  ordered("actual_w_quotients_before_offnine",actual.body,"have earlierQuotients","have cuts := quotient_pair_off_nine");
  ordered("count_two_before_earlier_walk",countProof.body,"have two","have earlier := walk");
  ordered("earlier_index_before_high",countProof.body,"rw [earlierIndex] at earlier","have high");
  ordered("same_earlier_UV_before_R",countProof.body,"have uBack","have rCell");
  ordered("earlier_A_before_adapter",countProof.body,"have aHere","exact earlier_high_one_ten_a_impossible");
  ordered("adapter_quotients_before_A",earlier.body,"have aPrevious","have aEarlier");
  ordered("adapter_UV_before_R",earlier.body,"have uPrevious","have rPreviousCell");
  ordered("adapter_R_before_prior",earlier.body,"have rEarlier","have prior");
  eq("walk.last_calls",(P.scanLean(endpoint.body).match(/\bwalk \(/g)||[]).length,1);
  eq("walk.earlier_calls",(P.scanLean(countProof.body).match(/\bwalk \(/g)||[]).length,1);
  eq("actual.tail_guards",actual.args.slice(-3),["four","one","ten"]);
  put("no_new_walk_constructor",!/\bhigh_direct_flat_to_existing_exit\b/.test(P.scanLean(source)));
  for(const bad of[/\bsorry\b/,/\badmit\b/,/\bby_contra\b/,/^axiom /m,/^import Mathlib/m,/\bnative_decide\b/,/\bunsafe\b/,/\bpartial\b/])put("syntax.forbidden."+bad.toString(),!bad.test(P.scanLean(source)));
  put("syntax.autoImplicit",source.includes("set_option autoImplicit false"));put("syntax.async",source.includes("set_option Elab.async false"));
  eq("source.imports",[...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.TwoEntryDirectFlatHighNineU11SigmaZero"]);
  eq("source.queries",[...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),["HighNinePositiveRAt","HighNinePositiveRHistoryData","high_nine_positive_r_from_older_history"]);
  const namespace="Direct196Nongrowth.TwoEntryDirectFlatHighNinePositiveRHistory";
  for(const key of["public","full"]){
    const body=input[key],offset=body.lastIndexOf("open "+namespace);
    put("audit."+key+".own_namespace",offset>=0&&body.indexOf("example",offset)>offset);
    for(const[n,line]of(body.match(/^open .+$/gm)||[]).entries())put("audit."+key+".open."+n,/^open [A-Za-z0-9_.]+(?: [A-Za-z0-9_.]+)*(?: \([A-Za-z0-9_.]+(?: [A-Za-z0-9_.]+)*\))?$/.test(line));
  }
  for(const row of equations.linear_rearrangements)eq("symbolic."+row.id,row.left.map((x,n)=>x-row.right[n]),row.left_minus_right);
  eq("symbolic.chronology_count",equations.chronology.length,13);eq("symbolic.endpoint_rho",equations.exact_endpoint.rho,1);
  eq("symbolic.endpoint_count",equations.exact_endpoint.count,1);eq("symbolic.same_j",equations.exact_endpoint.original_j_preserved,true);
  eq("symbolic.no_enumeration",equations.scalar_enumeration,false);eq("symbolic.no_independent_bits",equations.independent_bit_assignment,false);
  eq("symbolic.no_realizability",equations.exact_endpoint.realizability,false);
  const rootPeer=parse("root_scalar_peer"),rootDecision=parse("root_scalar_peer_decision"),rootHandoff=parse("root_handoff");
  eq("root_peer.source",rootPeer.selected,H.ident(input.root_scalar));eq("root_peer.decision",rootPeer.decision,H.ident(input.root_scalar_peer_decision));
  eq("root_peer.counts",rootPeer.counts,{records:11,total:103,passed:103,failed:0,math_topics:16,private_declarations:6,public_declarations:0,axiom_queries:0});
  for(const row of rootPeer.records)for(const f of["bytes","sha256","git_blob"])eq("root_peer.member."+row.path+"."+f,H.ident(row.body)[f],row.identity[f]);
  put("root_peer.native_present",Object.prototype.hasOwnProperty.call(rootDecision.execution,"native"));eq("root_peer.native",rootDecision.execution.native,false);
  put("root_handoff.native_present",Object.prototype.hasOwnProperty.call(rootHandoff.execution,"native"));eq("root_handoff.native_numeric_zero",rootHandoff.execution.native,0);
  eq("root_handoff.obligations",rootHandoff.obligations.length,8);
  put("root_handoff.historical_unverified",rootHandoff.status.includes("UNVERIFIED"));
  for(const [field,key]of[["source","root_scalar"],["peer_complete","root_scalar_peer"],["peer_decision","root_scalar_peer_decision"],["handoff","root_handoff"]])eq("root_binding."+field,supply.root_scalar_binding[field],H.ident(input[key]));
  const pd=parse("parent_peer_decision"),pc=parse("parent_peer_complete"),pr=parse("parent_peer_receipt");
  eq("parent_peer.source",pc.selected.source,H.ident(input.parent_source).git_blob);eq("parent_peer.public",pc.selected.public,H.ident(input.parent_public).git_blob);
  eq("parent_peer.full",pc.selected.full,H.ident(input.parent_full).git_blob);eq("parent_peer.api",pc.selected.api,H.ident(input.parent_api).git_blob);
  eq("parent_peer.receipt",ident(pr.complete),H.ident(input.parent_peer_complete));eq("parent_peer.decision",pc.decision,H.ident(input.parent_peer_decision));
  put("parent_peer.native_present",Object.prototype.hasOwnProperty.call(pd.execution,"native"));eq("parent_peer.native",pd.execution.native,false);
  put("parent_peer.uncompiled",pd.status.includes("UNCOMPILED"));
  eq("parent_peer.count",pc.counts.independent,2364);eq("parent_peer.failed",pc.counts.failed,0);
  for(const row of pc.records)for(const f of["bytes","sha256","git_blob"])eq("parent_peer.member."+row.path+"."+f,H.ident(row.body)[f],row.identity[f]);
  for(const[field,key]of[["selected_child","source"],["parent_source","parent_source"],["parent_public","parent_public"],["parent_full","parent_full"],["peer_decision","parent_peer_decision"],["peer_complete","parent_peer_complete"],["peer_receipt","parent_peer_receipt"],["historical_api","api"],["historical_supply","supply"]])eq("additive_binding."+field,binding[field],H.ident(input[key]));
  eq("additive_binding.api_pending",binding.historical_parent_status,api.construction.parent_status);
  eq("additive_binding.supply_pending",binding.historical_supply_status,supply.inherited_custody.parent_peer_status);
  eq("additive_binding.pending_preserved",binding.original_pending_preserved,true);
  eq("additive_binding.source_changed",binding.source_audits_changed,false);eq("additive_binding.claim_changed",binding.mathematical_claims_unchanged,true);
  eq("additive_binding.native",binding.native_admission,false);
  eq("supply.inputs",supply.raw17.exact_inputs,exactInputs);eq("supply.parent_first",supply.raw17.parent_first,true);
  for(const f of["fresh_row","fresh_exit","fresh_count","actual_wrapper","raw_FirstGReturn_PostReturn"])eq("supply."+f,supply.raw17[f],false);
  eq("supply.no_new_premise",supply.raw17.new_caller_premises,0);
  for(const f of["new_caller_premise","fixed_i","fixed_s","Q18_equality"])eq("supply.room."+f,supply.room[f],false);
  eq("supply.eight_obligations",supply.obligations.length,8);
  for(const r of supply.reused_contracts){const n=Number(r.api_pointer.split("/").pop()),d=api.supplied_and_used_contracts[n];eq("supply.contract."+r.qualified+".owner",r.owner,d.owner);eq("supply.contract."+r.qualified+".name",r.qualified,d.qualified);eq("supply.contract."+r.qualified+".args",r.args,d.args);}
  for(const f of["whole_high_Q9_exclusion","actual196_exclusion","raw_FirstGReturn_PostReturn","new_actual_wrapper","imported_Q18_equality","fixed_i"])eq("scope."+f,api.scope[f],false);
  eq("scope.native",api.native,false);put("scope.peer_pending",api.independent_review.startsWith("PENDING"));
  eq("topics.count",topics.count,topics.topics.length);eq("topics.expected",topics.count,46);
  put("history.predecessor_preserved",history.events.some(x=>x.event==="first_source_published"));
  put("history.label_correction",history.events.some(x=>x.event==="proof_local_label_correction"));
  put("history.parent_pending_preserved",history.events.some(x=>x.event==="parent_status_at_construction"));
  put("history.native_present",Object.prototype.hasOwnProperty.call(history,"native"));eq("history.native_numeric_zero",history.native,0);eq("history.proof_invocations",history.proof_invocations,0);eq("history.prior_sources_modified",history.prior_sources_modified,0);
  const passed=records.filter(x=>x.pass).length;
  return{schema:"p196.replayable_source_data_report.v1",status:passed===records.length?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"CHANGES_REQUESTED_SOURCE_DATA",selected_source:sourceId,total:records.length,passed,failed:records.length-passed,records,mathematical_topics:topics.count,execution:{cloud_javascript_source_data:true,lean:false,native:false,host:false,provider:false,ref:false,scalar_enumeration:false},qualification:"Whole identity/API/audit/inverse checks, exact source joins and two fixed symbolic rearrangements. These checks do not elaborate Lean, replace independent mathematical review, or establish native admission."};
}