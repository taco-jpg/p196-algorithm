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
  eq("source.declaration_count",ownNames.length,14);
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
  eq("copy.count",api.literal_private_copies.length,8);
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
  eq("audit.public.counts",generated.public_counts,{assertions:3,arguments:40,complete_body_assertions:2,terminal_exact_rfl_subset:2});
  eq("audit.full.counts",generated.full_counts,{assertions:415,arguments:3975,complete_body_assertions:238,terminal_exact_rfl_subset:232});
  eq("api.public.counts",api.counts.public,generated.public_counts);
  eq("api.full.counts",api.counts.full,generated.full_counts);
  const full=A(input.full,AP),pub=A(input.public,AP),parent=A(input.parent_full,AP);
  eq("audit.parent.count",parent.length,412);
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
  eq("used.count",api.supplied_and_used_contracts.length,39);
  const parentDecl=P.apiDecl(input.parent_source,"high_nine_dominance_from_older_history",H.ident(input.parent_source).git_blob);
  const endpoint=P.apiDecl(source,"high_nine_reflected_zero_from_older_history",H.ident(source).git_blob);
  eq("raw17.binders",endpoint.binders,parentDecl.binders);
  eq("raw17.args",endpoint.args,["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"]);
  put("raw17.whole_parent_first",endpoint.type.startsWith("("+parentDecl.type+") ∧"));
  eq("raw17.api_parent",api.original17.parent_declaration,parentDecl);
  eq("raw17.no_new_premise",api.original17.new_caller_premises,0);
  eq("raw17.no_new_exit",api.original17.new_exit_witness,false);
  eq("raw17.supply",supply.raw17.exact_inputs,endpoint.args);
  const refined=P.apiDecl(source,"HighNineZeroReflectedCountData",H.ident(source).git_blob);
  const result=P.apiDecl(source,"HighNineZeroReflectedFData",H.ident(source).git_blob);
  put("pointwise.parent_first",refined.body.startsWith("HighNineAncestorDominanceData L W P J a r u v q h p g b c e s ∧"));
  const guard="u s = 1 → r s = 0 → carry r s = 1 → carry b (s - 2) = 0 → carry b (L - (s - 2)) = 0 → carry c (s - 2) = 0 → carry c (L - (s - 2)) = 0 → carry e (L - (s - 2)) = 0 →";
  put("guard.complete_actual_antecedents",norm(refined.body).includes(guard));
  put("count.original_selected",norm(refined.body).endsWith("HighNineZeroReflectedFData L J e f s ∧ count = 1)"));
  const profileFields=[
    "0 < s - 3","s + 1 < J","e (s - 3) = 10","e (s - 2) = 0","e (s - 1) = 11",
    "carry e (s - 3) = 0","carry e (L - (s - 3)) = 1","carry e (s - 2) = 1","carry e (L - (s - 2)) = 0",
    "f (s - 4) = 18","f (s - 3) = 10","f (s - 2) = 9","f (s - 1) = 1",
    "carry f (s - 4) ≤ 1","carry f (s - 3) = 1","carry f (s - 2) = 1","carry f (s - 1) = 1","carry f s = 0",
    "carry f (J - (s - 4)) = 1","carry f (J - (s - 3)) = 1","carry f (J - (s - 2)) = 0","carry f (J - (s - 1)) = 0","carry f (J - s) ≤ 1"];
  for(const [i,span]of profileFields.entries())put("public.profile."+i,norm(result.body).includes(norm(span)));
  const spans=[
    ["parent_call","high_nine_dominance_from_older_history L W P J a r u v q h p g b c e f old"],
    ["same_selected_count","retained.2 k positiveK before i highExit count positive bounded walk nine"],
    ["same_index_application","(i + 2 * count) i (3 + k) count old data rfl positive walk"],
    ["dominance_zero","(data.2 one zero rho bLow bBack cLow cBack).2 muZero"],
    ["same_earlier_record","have earlier := data.1.1.2.2 one zero rho"],
    ["same_entrance_record","have entrance := data.1.2 one zero rho bLow bBack cLow cBack"],
    ["same_system","rcases old.1.1.1 with"],
    ["same_B","rcases old.1.1.2.2.1 with"],
    ["same_C","rcases old.2.1 with"],
    ["same_EF","rcases old.2.2.1 with"],
    ["first_positive","have positiveF : 0 < s - 3 := by"],
    ["E_initial_contradiction","rw [atZero] at ePrevious"],
    ["same_E_pairs","ab endB mapB ac endC mapC ae endE mapE"],
    ["first_window","actual_a_window J L f e (s - 3) (by omega) af endF mapF"],
    ["F_last_cell","actual_growing_cell J f (s - 1) af endF"],
    ["window10_0","GrowingAWindow previous x y d l outer out back inner nextOut nextInner 10 0"],
    ["following11","GCell z y 11 nextOut inner finalOut nextInner finalInner"],
    ["middle_zero","zero_output_remainders y x out inner nextOut back"],
    ["F9","have middleNine : y = 9 := by omega"],
    ["F10","have previousTen : x = 10 := by omega"],
    ["F18","have oldestEighteen : previous = 18 := by omega"],
    ["F1","have finalOne : z = 1 := by omega"],
    ["single_case_retained","by_cases single : count = 1"],
    ["count_many","have many : 2 ≤ count := by omega"],
    ["legal_previous_step","have previousStep := walk (count - 2) (by omega)"],
    ["whole_middle_projection","have middle := previousStep.2.2.2.2.2.1"],
    ["same_middle_index","i + 2 * (count - 2) + 1 = s - 3"],
    ["actual_innerU","rw [nextIndex, uEarlyBack] at uInner"],
    ["actual_innerV","rw [nextIndex, vEarlyBack] at vInner"],
    ["actual_U17","have uMiddle : u (s - 3) = 17 := by"],
    ["actual_R_cell","actual_ng_cell W r (s - 3) ar endR"],
    ["actual_R8","have rEight : r (s - 3) = 8 := by"],
    ["actual_A_window","actual_a_window L W a r (s - 3) widthA aa endA mapA positiveF"],
    ["A_correlated","a (s - 4) = 6 + 9 * carry a (s - 3) ∧ carry a (s - 3) ≤ 1"],
    ["B_correlated","b (s - 4) = 3 + 4 * carry a (s - 3)"],
    ["C_correlated","c (s - 4) = 11 + 2 * carry a (s - 3)"],
    ["E_correlated","e (s - 4) = 5 + carry a (s - 3)"],
    ["actual_B_previous","actual_ng_cell L b (s - 4) ab endB"],
    ["actual_C_previous","actual_ng_cell L c (s - 4) ac endC"],
    ["actual_E_previous","actual_ng_cell L e (s - 4) ae endE"],
    ["earlier_F_positive","have earlierFPositive : 0 < s - 4 := by"],
    ["actual_F0_contradiction","rw [atZero] at fPrevious"],
    ["earlier_reflected_recurrence","folded_carry_transition f J (s - 4 - 1) (by omega) af.2.2.2.1"],
    ["true_reflected_index","J - 1 - (s - 4 - 1) = J - (s - 4)"],
    ["prior_floor","10 * carry f (J - (s - 4 - 1)) ≤ f (s - 4 - 1) + 1"],
    ["earlier_growing_F","actual_growing_eq J f (s - 4) af endF earlierFPositive"],
    ["same_F_output","rw [mapF (s - 4) (by omega), priorNext, fPrevious, fLow, fOuter] at emitted"],
    ["actual_E_lower","have eLower : 8 ≤ e (s - 4) := by omega"]
  ];
  for(const [id,span]of spans)put("source."+id,norm(source).includes(norm(span)));
  const fp=P.apiDecl(source,"actual_zero_reflected_f",H.ident(source).git_blob);
  const count=P.apiDecl(source,"actual_zero_reflected_count",H.ident(source).git_blob);
  put("ordering.F_positive_before_window",fp.body.indexOf("have positiveF")<fp.body.indexOf("have actual := actual_a_window"));
  put("ordering.many_before_walk",count.body.indexOf("have many")<count.body.indexOf("walk (count - 2)"));
  put("ordering.middle_index_before_use",count.body.indexOf("have middleIndex")<count.body.indexOf("have uMiddle"));
  put("ordering.earlier_F_positive_before_recurrence",count.body.indexOf("have earlierFPositive")<count.body.indexOf("have previousF"));
  put("ordering.earlier_F_positive_before_growing",count.body.indexOf("have earlierFPositive")<count.body.indexOf("have emitted"));
  put("ordering.count_contradiction",count.body.indexOf("have eValue")<count.body.indexOf("have eLower"));
  eq("room.no_added_API",api.derived_room.new_room_premise,false);
  eq("room.no_added_supply",supply.room.new_caller_premise,false);
  eq("chronology.no_new_count",api.chronology.new_count_witness,false);
  eq("source.import",[...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.TwoEntryDirectFlatHighNineReflectedDominance"]);
  const ns="Direct196Nongrowth.TwoEntryDirectFlatHighNineZeroReflectedCount";
  put("source.middle_owner_open",source.includes("open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility\n"));
  for(const key of ["public","full"]) {
    const body=input[key],ownOpen=body.lastIndexOf("open "+ns);
    put("audit."+key+".own_open",ownOpen>=0&&body.indexOf("example",ownOpen)>ownOpen);
    for(const [i,line]of (body.match(/^open .+$/gm)||[]).entries())
      put("audit."+key+".open."+i,/^open [A-Za-z0-9_.]+(?: [A-Za-z0-9_.]+)*(?: \([A-Za-z0-9_.]+(?: [A-Za-z0-9_.]+)*\))?$/.test(line));
  }
  eq("source.queries",[...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),
    ["HighNineZeroReflectedFData","HighNineZeroReflectedCountData","high_nine_reflected_zero_from_older_history"]);
  for(const bad of [/\bsorry\b/,/\badmit\b/,/\bby_contra\b/,/^axiom /m,/^import Mathlib/m,/\bnative_decide\b/,/\bunsafe\b/,/\bpartial\b/])
    put("source.forbidden."+bad.toString(),!bad.test(P.scanLean(source)));
  put("source.autoImplicit",source.includes("set_option autoImplicit false"));
  put("source.async",source.includes("set_option Elab.async false"));

  const projected=equations.survivor_projection;
  eq("projection.rows",projected.map(x=>x.row),["B","C","E"]);
  for(let r=0;r<projected.length;r++) {
    const c=projected[r];
    if(r)eq("projection."+c.row+".shared_outputs",c.outputs,projected[r-1].values);
    for(let n=0;n<3;n++) {
      const x=c.values[n],y=c.outputs[n],l=c.ordinary[n],b=c.reflected[n],lo=c.ordinary[n+1],bi=c.reflected[n+1];
      eq("projection."+c.row+n+".emission",y+10*(lo+b),2*x+l+bi);
      eq("projection."+c.row+n+".ordinary",Math.floor((x+l)/10),lo);
      eq("projection."+c.row+n+".reflected",Math.floor((x+bi)/10),b);
    }
  }
  const add=(a,b)=>a.map((v,i)=>v+b[i]),sub=(a,b)=>a.map((v,i)=>v-b[i]),mul=(n,a)=>a.map(v=>n*v);
  const range=a=>[a[0]+a.slice(1).reduce((s,c)=>s+Math.min(0,c),0),a[0]+a.slice(1).reduce((s,c)=>s+Math.max(0,c),0)];
  const constant=(n,size)=>[n,...Array(size-1).fill(0)];
  for(const c of equations.hypothetical_many.previous_cells) {
    eq("affine.previous."+c.row+".emission",add(c.y,mul(10,add(c.lo,c.b))),add(mul(2,c.x),add(c.l,c.bi)));
    const ordinary=range(sub(add(c.x,c.l),mul(10,c.lo))),reflected=range(sub(add(c.x,c.bi),mul(10,c.b)));
    put("affine.previous."+c.row+".ordinary",ordinary[0]>=0&&ordinary[1]<=9);
    put("affine.previous."+c.row+".reflected",reflected[0]>=0&&reflected[1]<=9);
  }
  const f=equations.F,cv=v=>v==="d"?[0,1,0]:v==="epsilon"?[0,0,1]:[v,0,0];
  eq("F.profile.values",f.values,[18,10,9,1]);
  eq("F.profile.ordinary",f.ordinary,["d",1,1,1,0]);
  eq("F.profile.reflected",f.reflected,[1,1,0,0,"epsilon"]);
  for(let k=0;k<4;k++){
    const ordinary=range(sub(add(cv(f.values[k]),cv(f.ordinary[k])),mul(10,cv(f.ordinary[k+1]))));
    const reflected=range(sub(add(cv(f.values[k]),cv(f.reflected[k+1])),mul(10,cv(f.reflected[k]))));
    put("F.profile."+k+".ordinary_remainder",ordinary[0]>=0&&ordinary[1]<=9);
    put("F.profile."+k+".reflected_remainder",reflected[0]>=0&&reflected[1]<=9);
  }
  for(let k=1;k<4;k++){
    const lhs=add(cv(f.outputs[k-1]),mul(10,add(cv(f.ordinary[k+1]),cv(f.reflected[k-1]))));
    const rhs=add(add(cv(f.values[k]),cv(f.values[k-1])),add(cv(f.ordinary[k]),cv(f.reflected[k])));
    eq("F.profile."+k+".growing_emission",lhs,rhs);
  }
  eq("F.profile.outputs",f.outputs,[10,0,11]);
  eq("chronology.symbolic_upper",equations.hypothetical_many.upper,"E(s-4)=5+z<=6");
  eq("chronology.symbolic_lower",equations.hypothetical_many.lower,"8<=E(s-4)");

  const peer=parsed("parent_peer_decision"),peerComplete=parsed("parent_peer_complete"),peerReceipt=parsed("parent_peer_receipt");
  eq("parent.peer.source",peer.source,H.ident(input.parent_source));
  eq("parent.peer.full",peer.full,H.ident(input.parent_full));
  eq("parent.peer.author_complete",peer.author_complete,H.ident(input.parent_complete).git_blob);
  eq("parent.peer.author_receipt",peer.author_receipt,H.ident(input.parent_receipt).git_blob);
  eq("parent.peer.status",peer.status,"PASS_INDEPENDENT_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
  eq("parent.peer.counts",peer.verification.root_counts,{total:1184,passed:1184,failed:0});
  for(const record of peerComplete.records)for(const field of ["bytes","sha256","git_blob"])
    eq("parent.peer.member."+record.path+"."+field,H.ident(record.body)[field],record.identity[field]);
  eq("parent.peer.receipt.complete",peerReceipt.complete,H.ident(input.parent_peer_complete));
  eq("scope.native",api.native,false);
  eq("scope.actual196_exclusion",api.scope.actual196_exclusion,false);
  eq("scope.fresh_exit",supply.raw17.fresh_exit,false);
  eq("scope.fresh_row",supply.raw17.fresh_row,false);
  eq("topics.count",topics.count,topics.topics.length);
  eq("topics.expected",topics.count,36);
  put("scope.count1_kept",api.scope.survivor.includes("count1 survivor"));
  put("scope.no_fixed_index",supply.remaining_obligation.includes("no fixed i"));
  put("contribution.root_credit",api.contribution.Root.includes("Proposed the F18/10/9/1 profile"));
  put("contribution.independent_peer",api.contribution.independent_peer.includes("Agent295"));
  const passed=records.filter(x=>x.pass).length;
  return {schema:"p196.replayable_source_data_report.v1",status:passed===records.length?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"CHANGES_REQUESTED_SOURCE_DATA",
    selected_source:H.ident(source),total:records.length,passed,failed:records.length-passed,records,mathematical_topics:topics.count,
    execution:{lean:false,native:false,host:false,provider:false,ref:false,scalar_enumeration:false},
    qualification:"Text/API/identity and fixed symbolic coefficient checks do not assert Lean elaboration or native acceptance."};
}