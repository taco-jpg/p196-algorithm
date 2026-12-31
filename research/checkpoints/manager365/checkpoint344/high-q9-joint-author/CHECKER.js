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
  eq("audit.public.counts",generated.public_counts,{assertions:3,arguments:49,complete_body_assertions:2,terminal_exact_rfl_subset:2});
  eq("audit.full.counts",generated.full_counts,{assertions:406,arguments:3857,complete_body_assertions:232,terminal_exact_rfl_subset:226});
  eq("api.public.counts",api.counts.public,generated.public_counts);
  eq("api.full.counts",api.counts.full,generated.full_counts);
  const full=A(input.full,AP),pub=A(input.public,AP),parent=A(input.parent_full,AP);
  eq("audit.parent.count",parent.length,403);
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
  eq("used.count",api.supplied_and_used_contracts.length,29);
  const parentDecl=P.apiDecl(input.parent_source,"high_nine_ra_from_older_history",H.ident(input.parent_source).git_blob);
  const endpoint=P.apiDecl(source,"high_nine_ancestor_from_older_history",H.ident(source).git_blob);
  eq("raw17.binders",endpoint.binders,parentDecl.binders);
  eq("raw17.args",endpoint.args,["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"]);
  put("raw17.whole_parent_first",endpoint.type.startsWith("("+parentDecl.type+") ∧"));
  eq("raw17.api_parent",api.original17.parent_declaration,parentDecl);
  eq("raw17.no_new_premise",api.original17.new_caller_premises,0);
  eq("raw17.supply",supply.raw17.exact_inputs,endpoint.args);
  const ancestor=P.apiDecl(source,"HighNineAncestorData",H.ident(source).git_blob);
  const earlier=P.apiDecl(source,"HighNineRhoOneEarlierData",H.ident(source).git_blob);
  put("retained.highNineRA_first",ancestor.body.startsWith("HighNineRAData L W P a r u v q h p g s ∧"));
  put("retained.both_prior_rho",ancestor.body.includes("carry r s = 0 ∧")&&ancestor.body.includes("carry r s = 1 ∧"));
  const six="carry b (s - 2) = 0 ∧ carry b (L - (s - 2)) = 0 ∧ carry c (s - 2) = 0 ∧ carry c (L - (s - 2)) = 0 ∧ carry e (s - 2) = 0 ∧ carry e (L - (s - 2)) = 0";
  put("guard.six_explicit",norm(earlier.body).includes("¬ ("+six+")"));
  eq("guard.api",norm(api.scope.guard),six);
  eq("guard.supply",norm(supply.explicit_guard),six);
  eq("guard.equations",norm(equations.conditional_chain.guard),six);
  put("guard.rho1_conditional",norm(ancestor.body).includes("u s = 1 → r s = 0 → carry r s = 1 →"));
  const snippets=[
    ["same_parent_call","have retained := high_nine_ra_from_older_history L W P J a r u v q h p g b c e f old"],
    ["same_retained_projection","(retained.2 k positiveK before i highExit).2 count positive bounded walk nine"],
    ["same_prior_call","high_nine_prior_digit L W P a r u v q h p g (i + 2 * count) ra"],
    ["start_actual","have hStart : h i = 9 := highExit.1.1.1"],
    ["hzero_actual","have hZero : h 0 = 3 := ports.1"],
    ["three_internal","have three : 3 ≤ i + 2 * count := by omega"],
    ["center_original","supplied_exit_center_bound W P q h p g k ctx.1 (by omega) before"],
    ["width_actual","have ancestorWidth : J + 1 = L := old.2.2.1.1"],
    ["Froom_internal","have fRoom : i + 2 * count + 1 < J := by omega"],
    ["last_original","have last := walk (count - 1) (by omega)"],
    ["last_index","i + 2 * (count - 1) = i + 2 * count - 2"],
    ["last_full","old three fRoom ra last.1 one zero rho"],
    ["prior_digit","(high_nine_prior_digit L W P a r u v q h p g s data).2 one zero"],
    ["u_gate","have uPrevious : carry u (s - 1) = 0"],
    ["v_gate","have vPrevious : carry v (s - 1) = 0 := gate.2.2.2.1"],
    ["r_shared","carry r (s - 1) = 1 ∧ carry r (W - (s - 1)) = 1"],
    ["u_early","have uEarly : u (s - 2) = 1 := by omega"],
    ["v_early","have vEarly : v (s - 2) = 4 := by omega"],
    ["r_cell_actual","actual_ng_cell W r (s - 2) ar endR (by omega)"],
    ["r_exact","r (s - 2) = 10 ∧ carry r (s - 2) = 0 ∧"],
    ["a_cell_actual","actual_growing_cell L a (s - 2) aa endA"],
    ["previous_quotient","folded_carry_transition a L (s - 3) (by omega) aa.2.2.2.1"],
    ["a_exact","a (s - 3) = 2 + 9 * carry a (s - 2) ∧"],
    ["a_cut_exact","carry a (L - (s - 3)) = carry a (s - 2)"],
    ["actual_bce_suppliers","old.1.1.2.2.1 old.2.1 old.2.2.1"],
    ["chain_actual","zero_ancestor_chain L a b c e (s - 2) kappa"],
    ["F_window_actual","actual_a_window J L f e (s - 1) (by omega) af endF mapF"],
    ["F_final_actual","actual_growing_cell J f (s + 1) af endF (by omega) room"],
    ["F_correct_outer","GCell z y last nextOut inner finalOut nextInner finalInner"],
    ["F_first_small","x + l ≤ 1 + 10 * out"],
    ["F_shared1","have sameFirst : out = back := by omega"],
    ["F_second_positive","1 + 10 * nextOut ≤ y + out"],
    ["F_second_small","y + out ≤ 3 + 10 * nextOut"],
    ["F_shared2","have sameSecond : nextOut = inner := by omega"],
    ["F_remainder4","y + nextInner ≤ 4 + 10 * inner"],
    ["F_contradiction","(high : 15 ≤ last) : False"],
    ["F_output_chain","e (t + 1) = 1 ∧ e (t + 2) = 3 ∧ e (t + 3) = 15 + kappa"]
  ];
  for(const [name,span]of snippets)put("source."+name,norm(source).includes(norm(span)));
  const rawBody=endpoint.body;
  put("ordering.Froom_before_last",rawBody.indexOf("have fRoom")<rawBody.indexOf("have last := walk"));
  put("ordering.Froom_before_consumer",rawBody.indexOf("have fRoom")<rawBody.indexOf("exact actual_rho_one_earlier"));
  const actualZero=P.apiDecl(source,"actual_zero_ancestor_inlets_impossible",H.ident(source).git_blob);
  put("ordering.private_room_input",actualZero.binders.includes("(room : s + 1 < J)"));
  eq("actual.F_map_domain",norm(P.apiDecl(input.outer_source,"EightSevenOuterIncoming",H.ident(input.outer_source).git_blob).body).includes("(∀ i, i < L → nextColumns f J i = e i)"),true);
  const directImports=[
    "P196.Direct196Nongrowth.TwoEntryDirectFlatHighNineRACompatibility",
    "P196.Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts",
    "P196.Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor",
    "P196.Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor"];
  eq("source.direct_imports",[...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),directImports);
  const ns="Direct196Nongrowth.TwoEntryDirectFlatHighNineAncestorCompatibility";
  for(const key of ["public","full"]) {
    const body=input[key],ownStart=body.indexOf("example",body.lastIndexOf("open "+ns));
    put("audit."+key+".own_open",body.lastIndexOf("open "+ns)>=0&&ownStart>body.lastIndexOf("open "+ns));
    for(const [n,line]of (body.match(/^open .+$/gm)||[]).entries())
      put("audit."+key+".open."+n,/^open [A-Za-z0-9_.]+(?: [A-Za-z0-9_.]+)*(?: \([A-Za-z0-9_.]+(?: [A-Za-z0-9_.]+)*\))?$/.test(line));
  }
  const queries=[...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  eq("source.public_queries",queries,["HighNineRhoOneEarlierData","HighNineAncestorData","high_nine_ancestor_from_older_history"]);
  for(const bad of [/\bsorry\b/,/\badmit\b/,/\bby_contra\b/,/^axiom /m,/^import Mathlib/m,/\bnative_decide\b/,/\bunsafe\b/,/\bpartial\b/])
    put("source.forbidden."+bad.toString(),!bad.test(P.scanLean(source)));
  put("source.strict_autoImplicit",source.includes("set_option autoImplicit false"));
  put("source.strict_async",source.includes("set_option Elab.async false"));
  function add(a,b){return [a[0]+b[0],a[1]+b[1]];}
  function sub(a,b){return [a[0]-b[0],a[1]-b[1]];}
  function mul(n,a){return [n*a[0],n*a[1]];}
  function interval(a){return [a[0]+Math.min(0,a[1]),a[0]+Math.max(0,a[1])];}
  function bounded(id,a,l,h){const r=interval(a);put(id,r[0]>=l&&r[1]<=h);}
  const chains=equations.conditional_chain.chains;
  eq("symbolic.chain_rows",chains.map(x=>x.row),["B","C","E"]);
  for(let row=0;row<chains.length;row++) {
    const c=chains[row];
    if(row)eq("symbolic."+c.row+".same_output",c.output_values,chains[row-1].source_values);
    for(let n=0;n<4;n++) {
      const x=c.source_values[n],y=c.output_values[n],l=c.ordinary_cuts[n],
        b=c.reflected_cuts[n],lo=c.ordinary_cuts[n+1],bi=c.reflected_cuts[n+1];
      const prefix="symbolic."+c.row+"."+n;
      eq(prefix+".emission",add(y,mul(10,add(lo,b))),add(mul(2,x),add(l,bi)));
      bounded(prefix+".digit",x,0,18);
      for(const [label,bit]of [["l",l],["b",b],["lo",lo],["bi",bi]])bounded(prefix+"."+label,bit,0,1);
      bounded(prefix+".ordinary_remainder",sub(add(x,l),mul(10,lo)),0,9);
      bounded(prefix+".reflected_remainder",sub(add(x,bi),mul(10,b)),0,9);
    }
  }
  eq("symbolic.original_A",chains[0].output_values,[[8,0],[9,0],[10,0],[4,9]]);
  eq("symbolic.final_E",chains[2].source_values,[[1,0],[1,0],[3,0],[15,1]]);
  bounded("symbolic.final_lower",chains[2].source_values[3],15,16);
  eq("scope.no_native",api.native,false);
  eq("scope.no_actual196_exclusion",api.scope.actual196_exclusion,false);
  eq("scope.no_new_exit",supply.raw17.fresh_exit,false);
  eq("scope.no_new_row",supply.raw17.fresh_row,false);
  eq("scope.no_new_room",supply.minimum_room.no_external_room,true);
  eq("topics.count",topics.count,topics.topics.length);
  eq("topics.expected_count",topics.count,34);
  put("scope.residual_explicit",supply.remaining_obligation.includes("No retained contract yet forces all six"));
  const passed=records.filter(x=>x.pass).length;
  return {schema:"p196.replayable_source_data_report.v1",status:passed===records.length?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"CHANGES_REQUESTED_SOURCE_DATA",
    selected_source:H.ident(source),total:records.length,passed,failed:records.length-passed,
    records,mathematical_topics:topics.count,execution:{lean:false,native:false,host:false,provider:false,ref:false,scalar_enumeration:false},
    qualification:"Text/API/identity/symbolic coefficient checks do not assert Lean elaboration or native acceptance."};
}