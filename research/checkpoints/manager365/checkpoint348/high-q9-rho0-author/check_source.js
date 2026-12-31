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
  eq("source.declaration_count",ownNames.length,9);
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
  eq("copy.count",api.literal_private_copies.length,5);

  let rebuilt=inverse.source.template;
  for(const copy of inverse.source.copies) {
    eq("inverse."+copy.name+".placeholder_count",rebuilt.split(copy.placeholder).length-1,1);
    rebuilt=rebuilt.replace(copy.placeholder,()=>copy.declaration);
  }
  const parentType=inverse.source.parent_type;
  eq("inverse.parent_type.owner",parentType.owner,H.ident(input.parent_source));
  const parentDecl=P.apiDecl(input.parent_source,"high_nine_rho_one_from_older_history",H.ident(input.parent_source).git_blob);
  eq("inverse.parent_type.body",parentType.body,parentDecl.type);
  eq("inverse.parent_type.count",rebuilt.split(parentType.placeholder).length-1,1);
  rebuilt=rebuilt.replace(parentType.placeholder,()=>parentType.body);
  eq("inverse.source.forward",rebuilt,source);
  let restored=source;
  for(const copy of inverse.source.copies){
    eq("inverse."+copy.name+".body_count",restored.split(copy.declaration).length-1,1);
    restored=restored.replace(copy.declaration,()=>copy.placeholder);
  }
  eq("inverse.parent_type.reverse_count",restored.split(parentType.body).length-1,1);
  restored=restored.replace(parentType.body,()=>parentType.placeholder);
  eq("inverse.source.reverse",restored,inverse.source.template);
  eq("inverse.source.identity",inverse.source.selected,H.ident(source));
  eq("inverse.no_prior_file_edit",inverse.source.base,"NEW_ADDITIVE_MODULE");
  const generated=Function("return "+input.generator)()({
    helper:input.helper,parser:parserPrefix,source,source_identity:H.ident(source),
    parent_full:input.parent_full,donor_public:input.donor_public
  });
  eq("audit.public.regenerated",generated.publicBody,input.public);
  eq("audit.full.regenerated",generated.fullBody,input.full);
  eq("audit.public.counts",generated.public_counts,{assertions:3,arguments:39,complete_body_assertions:2,terminal_exact_rfl_subset:2});
  eq("audit.full.counts",generated.full_counts,{assertions:432,arguments:4205,complete_body_assertions:249,terminal_exact_rfl_subset:243});
  eq("api.public.counts",api.counts.public,generated.public_counts);
  eq("api.full.counts",api.counts.full,generated.full_counts);
  eq("audit.donor_section",H.ident(generated.donorSection),inverse.audits.donor_section_identity);
  eq("audit.own_section",H.ident(generated.section),inverse.audits.own_section_identity);
  const full=A(input.full,AP),pub=A(input.public,AP),parent=A(input.parent_full,AP),donor=A(input.donor_public,AP);
  eq("audit.parent.count",parent.length,422);
  eq("audit.donor.count",donor.length,7);
  eq("audit.full.parent_plus_donor_plus_own",full.length,parent.length+donor.length+pub.length);
  const pieces=[...parent,...donor,...pub];
  for(let n=0;n<pieces.length;n++)for(const field of ["query","block","binders","type","proof","args"])
    eq("audit.literal."+n+"."+field,full[n][field],pieces[n][field]);
  const fmap=new Map(full.map(x=>[x.query,x]));
  eq("audit.unique_queries",fmap.size,full.length);
  for(const d of api.supplied_and_used_contracts){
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
  eq("used.count",api.supplied_and_used_contracts.length,69);
  const endpoint=P.apiDecl(source,"high_nine_rho_zero_b_from_older_history",H.ident(source).git_blob);
  eq("raw17.binders",endpoint.binders,parentDecl.binders);
  eq("raw17.args",endpoint.args,["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"]);
  put("raw17.whole_parent_first",endpoint.type.startsWith("("+parentDecl.type+") ∧"));
  eq("raw17.api_parent",api.original17.parent_declaration,parentDecl);
  eq("raw17.api_binders",api.original17.child_binders,endpoint.binders);
  eq("raw17.no_new_premise",api.original17.new_caller_premises,0);
  eq("raw17.no_new_exit",api.original17.new_exit_witness,false);
  eq("raw17.supply",supply.raw17.exact_inputs,endpoint.args);
  const refined=P.apiDecl(source,"HighNineRhoZeroBData",H.ident(source).git_blob);
  eq("pointwise.exact_body",norm(refined.body),"HighNineRhoOneExcludedData L W P J a r u v q h p g b c e f s count ∧ (u s = 1 → r s = 0 → carry r s = 0 ∧ HighNineZeroRAProfile L a r s ∧ HighNineRhoZeroBProfile L a b s)");
  eq("pointwise.args",refined.args,["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","s","count"]);
  const profile=P.apiDecl(source,"HighNineRhoZeroBProfile",H.ident(source).git_blob);
  const proof=P.apiDecl(source,"ten_nine_five_from_window",H.ident(source).git_blob);
  const window=P.apiDecl(source,"actual_b_inverse_window",H.ident(source).git_blob);
  eq("profile.args",profile.args,["L","a","b","s"]);
  eq("proof.args",proof.args,["L","a","b","s","window","ten","nine","five"]);
  put("profile.window_first",profile.body.startsWith("ActualBInverseWindow L a b s ∧"));
  const fields=[
    "a (s - 1) = 10","a s = 9","a (s + 1) = 5",
    "carry b (s - 1) ≤ 1","carry b s ≤ 1",
    "carry b (L - (s - 1)) = carry b s",
    "carry b (L - s) = carry b (s - 1)",
    "b (s - 1) + carry b (s - 1) = 5 + 10 * carry b s",
    "b (s + 1) = 2 + 10 * (1 - carry b s)",
    "carry b (L - (s + 1)) = 1 - carry b s",
    "carry b (s + 2) = 1 - carry b s",
    "b s = 4 + 10 * carry b (s - 1)",
    "carry b (s + 1) = carry b (s - 1)",
    "carry b (L - (s + 2)) = 1 - carry b (s - 1)",
    "b s = 9","carry b (s - 1) + carry b s = 1",
    "carry b (s + 1) = carry b s",
    "carry b (L - (s + 2)) = 1 - carry b s"
  ];
  for(const[i,field]of fields.entries())put("profile.field."+i,norm(profile.body).includes(field));
  eq("profile.middle_alternatives",(profile.body.match(/∨/g)||[]).length,1);
  eq("profile.no_fresh_cuts",(P.scanLean(profile.body).match(/\b(?:epsilon|eta)\b/g)||[]).length,0);
  const spans=[
    ["parent_call","high_nine_rho_one_from_older_history L W P J a r u v q h p g b c e f old"],
    ["same_count_j","retained.2 k positiveK before i highExit count positive bounded walk nine"],
    ["same_rho_exclusion","have notOne := data.2 one zero"],
    ["same_RA_projection","data.1.1.1.1.1.1.1"],
    ["same_RA_room","⟨_gate, _previousUV, _currentUV, _followingUV, positiveS, room, _actual, _priorBounds, _rProfiles, conditional⟩"],
    ["same_RA_conditional","have profiles := conditional one zero"],
    ["both_RA_modes","rcases profiles with first | second"],
    ["actual_B_supplier","have incoming : EightAcceptedIncoming L a b := old.1.1.2.2.1"],
    ["same_B_window","actual_b_inverse_window L a b (i + 2 * count) incoming (by omega) room"],
    ["full_A_profile_retained","Or.inl ⟨rho, ten, aNine, five, aLow, aOuter, aOut, aBack, aInner, aNext⟩"],
    ["actual_scalar_call","ten_nine_five_from_window L a b (i + 2 * count) window ten aNine five"],
    ["rho1_rejected","exact False.elim (notOne second.1)"],
    ["window_retained","have retained := window"],
    ["three_inverse_records","rcases window with ⟨_positive, _room, _incoming, previous, current, following⟩"],
    ["previous_target","rw [ten] at previous"],
    ["current_target","rw [nine] at current"],
    ["following_target","rw [five] at following"],
    ["previous_modes","rcases pmodes with regular | exceptional"],
    ["previous_exception_false","have impossible : 10 = 9 := exceptional.1"],
    ["following_modes","rcases fmodes with regular | exceptional"],
    ["following_exception_false","have impossible : 5 = 9 := exceptional.1"],
    ["current_modes","rcases cmodes with regular | exceptional"],
    ["current_exception_retained","exact Or.inr ⟨coefficient, by omega, ordinary, by omega⟩"],
    ["same_previous_reflection","previousRegular.1.symm"],
    ["same_next_bits","previousInner, previousRegular.2, ?_, currentInner"]
  ];
  for(const[id,span]of spans)put("source."+id,norm(source).includes(norm(span)));
  const ordered=(id,body,left,right)=>put("ordering."+id,body.indexOf(left)>=0&&body.indexOf(left)<body.indexOf(right));
  ordered("RA_before_actual_window",endpoint.body,"rcases ra with","have window");
  ordered("incoming_before_window",endpoint.body,"have incoming","have window");
  ordered("window_before_profile",endpoint.body,"have window","exact ten_nine_five_from_window");
  ordered("retained_before_inverse_destruction",proof.body,"have retained","rcases window");
  ordered("following_regular_before_middle",proof.body,"have followingRegular","rcases cmodes");
  for(const field of ["positive","room"])put("supplier.window_has_"+field,window.args.includes(field));
  eq("supplier.generic_inverse_calls",(P.scanLean(window.body).match(/\bcell_inverse\b/g)||[]).length,3);
  eq("scope.no_old_gate_call",(P.scanLean(source).match(/\bnine_a_actual_b_window\b/g)||[]).length,0);
  eq("scope.no_new_walk_call",(P.scanLean(proof.body).match(/\bwalk\s+/g)||[]).length,0);
  const incoming=P.apiDecl(input.incoming_source,"EightAcceptedIncoming",H.ident(input.incoming_source).git_blob);
  for(const field of ["Admissible L b","carry b L = 0","∀ i, i < L → nextColumns b L i = a i"])
    put("supplier.B."+field,norm(incoming.body).includes(field));
  const ra=P.apiDecl(input.prior_ra_source,"HighNineRAData",H.ident(input.prior_ra_source).git_blob);
  for(const field of ["2 ≤ s","s + 1 < L","ActualAGrowingWindow L W a r s","HighNineZeroRAProfile L a r s"])
    put("supplier.RA."+field,norm(ra.body).includes(field));
  eq("source.imports",[...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[
    "P196.Direct196Nongrowth.TwoEntryDirectFlatHighNineRhoOneExclusion",
    "P196.Direct196Nongrowth.TwoEntryTenNineBIncomingGate"]);
  const ns="Direct196Nongrowth.TwoEntryDirectFlatHighNineRhoZeroBIncoming";
  for(const key of ["public","full"]){
    const body=input[key],ownOpen=body.lastIndexOf("open "+ns);
    put("audit."+key+".own_open",ownOpen>=0&&body.indexOf("example",ownOpen)>ownOpen);
    for(const[i,line]of (body.match(/^open .+$/gm)||[]).entries())
      put("audit."+key+".open."+i,/^open [A-Za-z0-9_.]+(?: [A-Za-z0-9_.]+)*(?: \([A-Za-z0-9_.]+(?: [A-Za-z0-9_.]+)*\))?$/.test(line));
  }
  put("audit.donor_open",generated.donorSection.indexOf("open Direct196Nongrowth.TwoEntryTenNineBIncomingGate")<generated.donorSection.indexOf("example"));
  eq("source.queries",[...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),["HighNineRhoZeroBProfile","HighNineRhoZeroBData","high_nine_rho_zero_b_from_older_history"]);
  for(const bad of [/\bsorry\b/,/\badmit\b/,/\bby_contra\b/,/^axiom /m,/^import Mathlib/m,/\bnative_decide\b/,/\bunsafe\b/,/\bpartial\b/])
    put("source.forbidden."+bad.toString(),!bad.test(P.scanLean(source)));
  put("source.autoImplicit",source.includes("set_option autoImplicit false"));
  put("source.async",source.includes("set_option Elab.async false"));
  eq("source_supply.no_new_room",api.source_supply.new_room_premise,false);
  eq("supply.no_new_room",supply.room.new_caller_premise,false);
  eq("supply.no_fixed_s",supply.room.fixed_s,false);
  eq("symbolic.parameters",equations.actual_parameters,{epsilon:"carry b(s-1)",eta:"carry b s",bounds:"epsilon<=1 andeta<=1"});
  eq("symbolic.A",[...equations.original_A.coefficients],[10,9,5]);
  const add=(a,b)=>a.map((x,i)=>x+b[i]),scale=(a,n)=>a.map(x=>x*n),sub=(a,b)=>a.map((x,i)=>x-b[i]);
  for(const mode of ["regular","exceptional"]){
    const d=equations[mode];
    eq("symbolic."+mode+".actual_outputs",d.outputs,[10,9,5]);
    eq("symbolic."+mode+".shared_ordinary_length",d.ordinary.length,4);
    eq("symbolic."+mode+".shared_reflected_length",d.reflected.length,4);
    for(let n=0;n<3;n++){
      const left=add([d.outputs[n],0,0],scale(add(d.ordinary[n+1],d.reflected[n]),10));
      const right=add(add(scale(d.B[n],2),d.ordinary[n]),d.reflected[n+1]);
      eq("symbolic."+mode+".emission"+n,sub(left,right),d.residuals[n]);
    }
  }
  eq("symbolic.regular.all_zero",equations.regular.residuals,[[0,0,0],[0,0,0],[0,0,0]]);
  eq("symbolic.exceptional.constraint",equations.exceptional.constraint_vector,[-1,1,1]);
  eq("symbolic.exceptional.middle",scale(equations.exceptional.constraint_vector,equations.exceptional.middle_residual_is_constraint_times),equations.exceptional.residuals[1]);
  eq("symbolic.exceptional.other_zero",[equations.exceptional.residuals[0],equations.exceptional.residuals[2]],[[0,0,0],[0,0,0]]);

  const parentComplete=parsed("parent_complete"),parentReceipt=parsed("parent_receipt");
  eq("parent.selected.source",parentComplete.selected.source,H.ident(input.parent_source));
  eq("parent.selected.full",parentComplete.selected.full_audit,H.ident(input.parent_full));
  eq("parent.receipt.complete",parentReceipt.complete,H.ident(input.parent_complete));
  for(const r of parentComplete.records)for(const f of ["bytes","sha256","git_blob"])eq("parent.member."+r.path+"."+f,H.ident(r.body)[f],r.identity[f]);
  const peerSets=[
    ["parent",parsed("parent_peer_decision"),parsed("parent_peer_complete"),parsed("parent_peer_receipt"),"parent_source","parent_peer_complete"],
    ["donor",parsed("donor_peer_decision"),parsed("donor_peer_complete"),parsed("donor_peer_receipt"),"donor_source","donor_peer_complete"],
    ["four_inlet",parsed("four_inlet_peer_decision"),parsed("four_inlet_peer_complete"),parsed("four_inlet_peer_receipt"),"four_inlet_source","four_inlet_peer_complete"]
  ];
  for(const[label,decision,complete,receipt,sourceKey,completeKey]of peerSets){
    eq("peer."+label+".source",decision.selected.source,H.ident(input[sourceKey]));
    eq("peer."+label+".receipt",receipt.complete,H.ident(input[completeKey]));
    put("peer."+label+".native_field",decision.execution!==null&&typeof decision.execution==="object"&&Object.prototype.hasOwnProperty.call(decision.execution,"native"));
    put("peer."+label+".native_exact",label==="donor"?decision.execution?.native===0:decision.execution?.native===false);
    put("peer."+label+".scope",decision.status.includes("UNCOMPILED"));
    for(const r of complete.records)for(const f of ["bytes","sha256","git_blob"])eq("peer."+label+".member."+r.path+"."+f,H.ident(r.body)[f],r.identity[f]);
  }
  eq("supply.later_parent_decision",supply.independent_review.later_parent_decision,H.ident(input.parent_peer_decision));
  eq("supply.later_parent_complete",supply.independent_review.later_parent_complete,H.ident(input.parent_peer_complete));
  eq("supply.later_parent_receipt",supply.independent_review.later_parent_receipt,H.ident(input.parent_peer_receipt));
  put("history.parent_pending_preserved",api.construction.parent_independent.includes("pending at construction"));
  eq("scope.native",api.native,false);
  eq("scope.actual196_exclusion",api.scope.actual196_exclusion,false);
  eq("scope.raw_PostReturn",api.scope.raw_FirstGReturn_PostReturn,false);
  eq("scope.fresh_exit",supply.raw17.fresh_exit,false);
  eq("scope.fresh_row",supply.raw17.fresh_row,false);
  eq("topics.count",topics.count,topics.topics.length);
  eq("topics.expected",topics.count,32);
  put("scope.independent_pending",api.independent_review.startsWith("PENDING"));
  const passed=records.filter(x=>x.pass).length;
  return {schema:"p196.replayable_source_data_report.v1",status:passed===records.length?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"CHANGES_REQUESTED_SOURCE_DATA",
    selected_source:H.ident(source),total:records.length,passed,failed:records.length-passed,records,mathematical_topics:topics.count,
    execution:{lean:false,native:false,host:false,provider:false,ref:false,scalar_enumeration:false},
    qualification:"Text/API/identity and fixed symbolic equation checks do not assert Lean elaboration, independent mathematical approval or native acceptance."};
}
