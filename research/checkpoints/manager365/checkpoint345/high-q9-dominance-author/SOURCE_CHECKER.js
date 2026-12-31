function check(input, manifest) {
  const {H,P}=Function(input.helper)();
  const parserPrefix=input.parser_carrier.slice(0,input.parser_carrier.indexOf("\nfunction "))+"\n";
  const {P:AP,A}=Function(parserPrefix+";return {P,A};")();
  const records=[];
  const put=(id,pass)=>records.push({id,pass:!!pass});
  const eq=(id,a,b)=>put(id,JSON.stringify(a)===JSON.stringify(b));
  const norm=s=>P.scanLean(s).replace(/\s+/g," ").trim();
  const parsed=k=>JSON.parse(input[k]);
  const byPin={};
  for(const item of manifest.inputs) {
    const body=input[item.key];
    put("input."+item.key+".present",typeof body==="string");
    if(typeof body!=="string")continue;
    const actual=H.ident(body);
    for(const field of ["bytes","sha256","git_blob"])eq("input."+item.key+"."+field,actual[field],item.identity[field]);
    byPin[item.identity.git_blob]=body;
  }
  const source=input.source,api=parsed("api"),inverse=parsed("inverse"),supply=parsed("supply"),
    equations=parsed("equations"),topics=parsed("topics");
  eq("api.selected.source",api.selected.source,H.ident(source));
  eq("api.selected.public",api.selected.public_audit,H.ident(input.public));
  eq("api.selected.full",api.selected.full_audit,H.ident(input.full));
  const ownNames=[...P.scanLean(source).matchAll(/^(?:private )?(?:noncomputable )?(?:def|theorem|abbrev|lemma)\s+([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
  eq("source.declaration_names",ownNames,api.own_declarations.map(x=>x.name));
  eq("source.declaration_count",ownNames.length,13);
  for(const d of api.own_declarations) {
    const actual=P.apiDecl(source,d.name,H.ident(source).git_blob);
    for(const field of ["kind","header","binders","type","args","body","declaration","qualified"])
      eq("own."+d.name+"."+field,actual[field],d[field]);
  }
  for(const copy of api.literal_private_copies) {
    const owner=byPin[copy.owner.git_blob];
    put("copy."+copy.name+".owner",typeof owner==="string");
    if(typeof owner!=="string")continue;
    const exact=P.apiDecl(owner,copy.name,copy.owner.git_blob);
    eq("copy."+copy.name+".literal",P.apiDecl(source,copy.name,H.ident(source).git_blob).declaration,exact.declaration);
    eq("copy."+copy.name+".record",copy.declaration,exact.declaration);
    eq("copy."+copy.name+".identity",copy.identity,H.ident(exact.declaration));
  }
  eq("copy.count",api.literal_private_copies.length,7);
  let rebuilt=inverse.source.template;
  for(const copy of inverse.source.copies) {
    eq("inverse."+copy.name+".placeholder_count",rebuilt.split(copy.placeholder).length-1,1);
    rebuilt=rebuilt.replace(copy.placeholder,()=>copy.declaration);
  }
  eq("inverse.source.forward",rebuilt,source);
  let restored=source;
  for(const copy of inverse.source.copies) {
    eq("inverse."+copy.name+".body_count",restored.split(copy.declaration).length-1,1);
    restored=restored.replace(copy.declaration,()=>copy.placeholder);
  }
  eq("inverse.source.reverse",restored,inverse.source.template);
  eq("inverse.source.identity",inverse.source.selected,H.ident(source));
  const generate=Function("return "+input.generator)();
  const generated=generate({helper:input.helper,parser:parserPrefix,source,
    source_identity:H.ident(source),parent_full:input.parent_full});
  eq("audit.public.regenerated",generated.publicBody,input.public);
  eq("audit.full.regenerated",generated.fullBody,input.full);
  eq("audit.public.counts",generated.public_counts,{assertions:3,arguments:39,complete_body_assertions:2,terminal_exact_rfl_subset:2});
  eq("audit.full.counts",generated.full_counts,{assertions:412,arguments:3935,complete_body_assertions:236,terminal_exact_rfl_subset:230});
  eq("api.public.counts",api.counts.public,generated.public_counts);
  eq("api.full.counts",api.counts.full,generated.full_counts);
  const full=A(input.full,AP),pub=A(input.public,AP),parent=A(input.parent_full,AP);
  eq("audit.parent.count",parent.length,409);
  eq("audit.full.parent_plus_own",full.length,parent.length+pub.length);
  for(let n=0;n<parent.length;n++)for(const field of ["query","block","binders","type","proof","args"])
    eq("audit.parent."+n+"."+field,full[n][field],parent[n][field]);
  for(let n=0;n<pub.length;n++)for(const field of ["query","block","binders","type","proof","args"])
    eq("audit.own."+n+"."+field,full[parent.length+n][field],pub[n][field]);
  const fmap=new Map(full.map(x=>[x.query,x]));
  eq("audit.unique_queries",fmap.size,full.length);
  for(const d of api.supplied_and_used_contracts) {
    const owner=byPin[d.owner];
    put("used."+d.name+".owner",typeof owner==="string");
    if(typeof owner!=="string")continue;
    const actual=P.apiDecl(owner,d.name,d.owner);
    for(const field of ["header","binders","type","body","args"])
      eq("used."+d.name+"."+field,actual[field],d[field]);
    const expected=A(P.publicExample(actual)+"\n\n#print axioms "+actual.qualified,AP)[0];
    const supplied=fmap.get(actual.qualified);
    put("used."+d.name+".audit_present",!!supplied);
    if(supplied)for(const field of ["binders","type","proof"])
      eq("used."+d.name+".audit_"+field,norm(supplied[field]),norm(expected[field]));
  }
  eq("used.count",api.supplied_and_used_contracts.length,35);
  const adapter=api.exact_private_adapter;
  eq("adapter.inverse_record",inverse.adapter,adapter);
  eq("adapter.owner_record",P.apiDecl(input.parent_source,adapter.name,H.ident(input.parent_source).git_blob).declaration,adapter.original);
  eq("adapter.selected_record",P.apiDecl(source,adapter.name,H.ident(source).git_blob).declaration,adapter.selected);
  eq("adapter.span_count",adapter.spans.length,4);
  let adapted=adapter.original;
  for(const [i,span] of adapter.spans.entries()) {
    eq("adapter.forward."+i+".unique",adapted.split(span.before).length-1,1);
    adapted=adapted.replace(span.before,()=>span.after);
  }
  eq("adapter.forward_exact",adapted,adapter.selected);
  for(const [i,span] of adapter.spans.slice().reverse().entries()) {
    eq("adapter.reverse."+i+".unique",adapted.split(span.after).length-1,1);
    adapted=adapted.replace(span.after,()=>span.before);
  }
  eq("adapter.reverse_exact",adapted,adapter.original);
  const BCold=adapter.original.slice(adapter.original.indexOf("  have b0Cell"),adapter.original.indexOf("  have e0Cell"));
  const BCnew=adapter.selected.slice(adapter.selected.indexOf("  have b0Cell"),adapter.selected.indexOf("  have e0Cell"));
  eq("adapter.four_BC_cells_literal",BCnew,BCold);

  const parentDecl=P.apiDecl(input.parent_source,"high_nine_entrance_from_older_history",H.ident(input.parent_source).git_blob);
  const endpoint=P.apiDecl(source,"high_nine_dominance_from_older_history",H.ident(source).git_blob);
  eq("raw17.binders",endpoint.binders,parentDecl.binders);
  eq("raw17.args",endpoint.args,["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"]);
  put("raw17.whole_parent_first",endpoint.type.startsWith("("+parentDecl.type+") ∧"));
  eq("raw17.api_parent",api.original17.parent_declaration,parentDecl);
  eq("raw17.no_new_premise",api.original17.new_caller_premises,0);
  eq("raw17.no_new_exit",api.original17.new_exit_witness,false);
  eq("raw17.supply",supply.raw17.exact_inputs,endpoint.args);
  const refined=P.apiDecl(source,"HighNineAncestorDominanceData",H.ident(source).git_blob);
  const result=P.apiDecl(source,"HighNineReflectedDominanceData",H.ident(source).git_blob);
  put("retained.whole_pointwise_first",refined.body.startsWith("HighNineAncestorEntranceData L W P J a r u v q h p g b c e s ∧"));
  const four="carry b (s - 2) = 0 → carry b (L - (s - 2)) = 0 → carry c (s - 2) = 0 → carry c (L - (s - 2)) = 0 →";
  put("guard.four_explicit",norm(refined.body).includes(four));
  eq("guard.api",norm(api.scope.guard),four);
  put("guard.rho_explicit",norm(refined.body).includes("u s = 1 → r s = 0 → carry r s = 1 →"));
  put("guard.no_E_ordinary",!refined.body.includes("carry e (s - 2) ="));
  put("guard.no_E_reflected",!refined.body.includes("carry e (L - (s - 2)) ="));
  const publicSpans=[
    "carry a (s - 2) ≤ carry e (L - (s - 2))",
    "carry e (L - (s - 2)) = 0 →",
    "carry a (s - 2) = 0","a (s - 3) = 2",
    "b (s - 3) = 1","c (s - 3) = 0","e (s - 3) = 10"
  ];
  for(const [i,span]of publicSpans.entries())put("public.correlated_field."+i,norm(result.body).includes(norm(span)));
  const spans=[
    ["parent_call","high_nine_entrance_from_older_history L W P J a r u v q h p g b c e f old"],
    ["same_selected_count","retained.2 k positiveK before i highExit count positive bounded walk nine"],
    ["parent_entry","have entry := data.2 one zero rho bLow bBack cLow cBack"],
    ["same_earlier_record","have earlier := data.1.2.2 one zero rho"],
    ["same_RA_record","have ra := data.1.1"],
    ["same_A_next","exact second.2.1"],
    ["B_actual","actual_ng_cell L b t ab endB"],
    ["C_actual","actual_ng_cell L c t ac endC"],
    ["E_actual","actual_ng_cell L e t ae endE"],
    ["opposite_actual_E_inlet","(eLow : carry e t = 1) (eBack : carry e (L - t) = 0)"],
    ["E_outputs","e t = 0 ∧ e (t + 1) = 11"],
    ["E_previous11","have ePrevious : e (s - 3) = 11 := by omega"],
    ["E_true_zero","⟨width, ae, endE, mapE, eZero"],
    ["positive_F","have positiveF : 0 < s - 3 := by"],
    ["positive_uses_coefficient","rw [atZero] at ePrevious"],
    ["crossed_same_maps","ab endB mapB ac endC mapC ae endE mapE"],
    ["F_same_window","actual_a_window J L f e (s - 3) (by omega) af endF mapF"],
    ["F_same_last","actual_growing_cell J f (s - 1) af endF"],
    ["F_previous_subtraction","s - 3 - 1 = s - 4"],
    ["F_true_shift","GCell z y 11 nextOut inner finalOut nextInner finalInner"],
    ["middle_zero_helper","zero_output_remainders y x out inner nextOut back"],
    ["window_full","GrowingAWindow previous x y d l outer out back inner nextOut nextInner 11 0"],
    ["middle_F9","have middleNine : y = 9 := by omega"],
    ["middle_reflected0","have middleBackZero : inner = 0 := by omega"],
    ["previous_F10","have previousTen : x = 10 := by omega"],
    ["zero_conditional","carry e (L - (s - 2)) = 0 → carry a (s - 2) = 0"],
    ["actual_dominance","have dominance : carry a (s - 2) ≤ carry e (L - (s - 2))"],
    ["survivor_kept","exact ⟨deltaZero, by omega, by omega, by omega, by omega⟩"]
  ];
  for(const [id,span]of spans)put("source."+id,norm(source).includes(norm(span)));
  const actual=P.apiDecl(source,"actual_reflected_dominance",H.ident(source).git_blob);
  put("ordering.parent_bits_before_split",actual.body.indexOf("deltaBound, muBound")<actual.body.indexOf("by_cases deltaZero"));
  put("ordering.positive_before_F",actual.body.indexOf("have positiveF")<actual.body.indexOf("have actual := actual_a_window"));
  put("ordering.positive_before_following_F",actual.body.indexOf("have positiveF")<actual.body.indexOf("have following := actual_growing_cell"));
  put("ordering.window_uses_same_E",actual.body.includes("rw [beforeIndex, currentIndex, afterIndex, ePrevious, crossed.1] at window"));
  put("ordering.last_uses_same_E",actual.body.includes("mapF (s - 1) (by omega), crossed.2] at following"));
  const finalArgs="(f (s - 4)) (f (s - 3)) (f (s - 2)) (f (s - 1)) (carry f (s - 4)) (carry f (s - 3)) (carry f (J - (s - 4))) (carry f (s - 2)) (carry f (J - (s - 3))) (carry f (J - (s - 2))) (carry f (s - 1)) (carry f (J - (s - 1))) (carry f s) (carry f (J - s)) window following";
  put("F_all_same_window_arguments",norm(actual.body).includes(finalArgs));
  eq("API.positivity.not_external",api.derived_F_positivity.new_room_premise,false);
  eq("supply.positivity.not_external",supply.derived_F_positivity.new_room_premise,false);
  eq("supply.adapter.count",supply.adapter.changes,4);
  eq("source.import",[...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.TwoEntryDirectFlatHighNineEntranceConstraint"]);
  const ns="Direct196Nongrowth.TwoEntryDirectFlatHighNineReflectedDominance";
  for(const key of ["public","full"]) {
    const body=input[key],ownOpen=body.lastIndexOf("open "+ns);
    put("audit."+key+".own_open",ownOpen>=0&&body.indexOf("example",ownOpen)>ownOpen);
    for(const [i,line]of (body.match(/^open .+$/gm)||[]).entries())
      put("audit."+key+".open."+i,/^open [A-Za-z0-9_.]+(?: [A-Za-z0-9_.]+)*(?: \([A-Za-z0-9_.]+(?: [A-Za-z0-9_.]+)*\))?$/.test(line));
  }
  eq("source.queries",[...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),
    ["HighNineReflectedDominanceData","HighNineAncestorDominanceData","high_nine_dominance_from_older_history"]);
  for(const bad of [/\bsorry\b/,/\badmit\b/,/\bby_contra\b/,/^axiom /m,/^import Mathlib/m,/\bnative_decide\b/,/\bunsafe\b/,/\bpartial\b/])
    put("source.forbidden."+bad.toString(),!bad.test(P.scanLean(source)));
  put("source.autoImplicit",source.includes("set_option autoImplicit false"));
  put("source.async",source.includes("set_option Elab.async false"));

  const crossed=equations.forbidden_pair.current_next;
  eq("crossed.rows",crossed.map(x=>x.row),["B","C","E"]);
  for(let r=0;r<crossed.length;r++) {
    const c=crossed[r];
    if(r)eq("crossed."+c.row+".same_outputs",c.outputs,crossed[r-1].values);
    for(let n=0;n<2;n++) {
      const x=c.values[n],y=c.outputs[n],l=c.ordinary[n],b=c.reflected[n],lo=c.ordinary[n+1],bi=c.reflected[n+1];
      eq("crossed."+c.row+n+".emission",y+10*(lo+b),2*x+l+bi);
      put("crossed."+c.row+n+".coefficient",0<=x&&x<=18);
      put("crossed."+c.row+n+".cuts",[l,b,lo,bi].every(v=>v===0||v===1));
      put("crossed."+c.row+n+".ordinary",0<=x+l-10*lo&&x+l-10*lo<=9);
      put("crossed."+c.row+n+".reflected",0<=x+bi-10*b&&x+bi-10*b<=9);
    }
  }
  eq("crossed.E.values",crossed[2].values,[0,11]);
  eq("crossed.forbidden_pair",[equations.forbidden_pair.delta,equations.forbidden_pair.mu,equations.forbidden_pair.E_previous],[1,0,11]);
  eq("equations.F_window",equations.forbidden_pair.F_window,"GrowingAWindow previous x y d l outer out back inner nextOut nextInner 11 0");
  eq("equations.F_last",equations.forbidden_pair.F_last,"GCell z y 11 nextOut inner finalOut nextInner finalInner");
  eq("equations.middle_zero",equations.forbidden_pair.middle_zero,["y+out=10*nextOut","x+inner=10*back"]);
  eq("equations.conclusion",equations.conclusion,"delta<=mu");
  eq("equations.survivor",equations.reflected_zero_survivor,["mu=0","delta=0","A(t-1)=2","B(t-1)=1","C(t-1)=0","E(t-1)=10"]);

  const peer=parsed("parent_peer_decision"),peerComplete=parsed("parent_peer_complete"),peerReceipt=parsed("parent_peer_receipt");
  eq("parent.peer.source",peer.source,H.ident(input.parent_source));
  eq("parent.peer.public.pin",peer.public.git_blob,"6be1e7a11c99be7b2307623397137e51d79d8bf1");
  eq("parent.peer.full",peer.full,H.ident(input.parent_full));
  eq("parent.peer.author_complete",peer.author_complete,H.ident(input.parent_complete).git_blob);
  eq("parent.peer.author_receipt",peer.author_receipt,H.ident(input.parent_receipt).git_blob);
  eq("parent.peer.status",peer.status,"PASS_INDEPENDENT_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
  eq("parent.peer.checks",peer.verification.root_counts,{total:1139,passed:1139,failed:0});
  for(const record of peerComplete.records)for(const field of ["bytes","sha256","git_blob"])
    eq("parent.peer.member."+record.path+"."+field,H.ident(record.body)[field],record.identity[field]);
  eq("parent.peer.receipt.complete",peerReceipt.complete,H.ident(input.parent_peer_complete));
  eq("scope.native",api.native,false);
  eq("scope.actual196_exclusion",api.scope.actual196_exclusion,false);
  eq("scope.fresh_exit",supply.raw17.fresh_exit,false);
  eq("scope.fresh_row",supply.raw17.fresh_row,false);
  eq("scope.excluded_pair",api.scope.excluded_pair,"delta1/mu0 only");
  eq("topics.count",topics.count,topics.topics.length);
  eq("topics.expected",topics.count,32);
  put("scope.survivor_open",supply.remaining_obligation.includes("mu0/delta0 survivor"));
  put("scope.wider_profiles_open",supply.remaining_obligation.includes("does not force the four B/C guards"));
  const passed=records.filter(x=>x.pass).length;
  return {schema:"p196.replayable_source_data_report.v1",status:passed===records.length?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"CHANGES_REQUESTED_SOURCE_DATA",
    selected_source:H.ident(source),total:records.length,passed,failed:records.length-passed,records,mathematical_topics:topics.count,
    execution:{lean:false,native:false,host:false,provider:false,ref:false,scalar_enumeration:false},
    qualification:"Text/API/identity and fixed symbolic coefficient checks do not assert Lean elaboration or native acceptance."};
}