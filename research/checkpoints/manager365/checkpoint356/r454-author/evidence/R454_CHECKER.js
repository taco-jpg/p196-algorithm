"use strict";
return function check(I, M) {
  const get=k=>{if(typeof I[k]!=="string")throw Error("Missing whole input "+k);return I[k];};
  const helpers=JSON.parse(get("HELPERS")),H=Function(helpers.H)();
  const E=Function(helpers.E+";return {apiDecl,binderArgs};")();
  const R=Function(helpers.R+";return {maskLeanPreservingLength,topBoundary};")();
  const P=Function(get("PARSER"))();
  const clean=s=>s===null?null:s.slice(0,R.maskLeanPreservingLength(s).trimEnd().length).trimEnd();
  const results=[];
  function chk(id,ok,detail){results.push({id,pass:!!ok,detail:detail===undefined?null:detail});}
  function eq(id,a,b){const av=JSON.stringify(a),bv=JSON.stringify(b);chk(id,av===bv,{actual:av.length>384?{complete_serialized_identity:H.ident(av)}:a,expected:bv.length>384?{complete_serialized_identity:H.ident(bv)}:b});}
  function named(xs,n){const ds=xs.filter(d=>d.name===n);if(ds.length!==1)throw Error("Required named contract "+n+" found "+ds.length);return ds[0];}
  const src=get("SOURCE"),pub=get("PUBLIC"),full=get("FULL"),api=JSON.parse(get("API"));
  const inv=JSON.parse(get("INVERSE")),supply=JSON.parse(get("SUPPLY")),argument=JSON.parse(get("ARGUMENT"));
  const parent=get("PARENT_SOURCE"),papi=JSON.parse(get("PARENT_API")),pfull=get("PARENT_FULL");
  const sourceId=H.ident(src);
  for(const x of M.inputs){eq("input."+x.role,H.ident(get(x.role)),x.identity);}
  eq("selected.source",api.selected.source,sourceId);
  eq("selected.public",api.selected.public,H.ident(pub));eq("selected.full",api.selected.full,H.ident(full));
  eq("source.imports",src.match(/^import [^\n]+/gm),["import P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorThree"]);
  eq("source.options",src.match(/^set_option [^\n]+/gm),["set_option autoImplicit false","set_option Elab.async false"]);
  const masked=R.maskLeanPreservingLength(src);
  eq("source.forbidden",masked.match(/\b(?:sorry|admit|by_contra|native_decide)\b|Nat\.find/g)||[],[]);
  const ns="Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorTransport";
  chk("source.namespace",src.includes("namespace "+ns+"\n")&&src.endsWith("end "+ns+"\n"));
  const names=[...src.matchAll(/^(?:private )?(?:def|theorem) (\S+)/gm)].map(m=>m[1]);
  eq("source.declaration_inventory",names,api.declarations.map(d=>d.name));
  const owners=new Map();
  for(const x of M.inputs.filter(x=>/^OWNER_/.test(x.role)))owners.set(x.identity.git_blob,get(x.role));
  owners.set(H.ident(parent).git_blob,parent);
  for(const d of api.declarations){
    const got=E.apiDecl(src,d.name,sourceId.git_blob);
    for(const k of ["header","binders","type","args","arity","body","declaration","namespace","qualified","kind","owner","offset"]){
      eq("own."+d.name+"."+k,got[k],d[k]);
    }
  }
  for(const d of api.used_contracts){
    const owner=owners.get(d.owner);if(typeof owner!=="string")throw Error("Missing defining source "+d.owner);
    const got=E.apiDecl(owner,d.name,d.owner),tag="owner."+d.owner+"."+d.name;
    for(const k of ["header","binders","type","args","arity","namespace","qualified","kind","owner","offset"])eq(tag+"."+k,got[k],d[k]);
    eq(tag+".literal_bounded_span",owner.slice(d.offset,d.offset+d.declaration.length),d.declaration);
    eq(tag+".full_functional_body",clean(got.body),clean(d.body));
  }
  eq("contracts.inherited",api.used_contracts.slice(0,papi.used_contracts.length),papi.used_contracts);
  eq("contracts.complete_parent",api.used_contracts.slice(papi.used_contracts.length,papi.used_contracts.length+papi.declarations.length),papi.declarations);
  for(const d of api.copied_private){
    const fresh=E.apiDecl(src,d.name,sourceId.git_blob),original=E.apiDecl(parent,d.name,H.ident(parent).git_blob);
    eq("copy."+d.name+".literal",fresh.declaration,original.declaration);
    eq("copy."+d.name+".record",d.declaration,original.declaration);
    eq("copy."+d.name+".identity",H.ident(d.declaration),d.identity);
    eq("copy."+d.name+".flag",d.literal,true);
  }
  const checkerConstruction=JSON.parse(get("CHECKER_CONSTRUCTION"));
  eq("checker.construction_parent",checkerConstruction.before,get("PARENT_CHECKER"));
  eq("checker.construction_selected",checkerConstruction.after,get("CHECKER"));
  for(const [label,adapt] of Object.entries({...inv.adaptations,checker:checkerConstruction})){
    let text=adapt.before;
    for(let k=0;k<adapt.operations.length;k++){
      const op=adapt.operations[k];eq("adapt."+label+"."+k+".before",H.ident(text),op.before_identity);
      for(const s of op.spans.slice().reverse()){
        eq("adapt."+label+"."+k+".forward_slice."+s.before_offset,text.slice(s.before_offset,s.before_offset+s.before.length),s.before);
        text=text.slice(0,s.before_offset)+s.after+text.slice(s.before_offset+s.before.length);
      }
      eq("adapt."+label+"."+k+".after",H.ident(text),op.after_identity);
    }
    eq("adapt."+label+".whole_forward",text,adapt.after);
    for(let k=adapt.operations.length-1;k>=0;k--){
      const op=adapt.operations[k];
      for(const s of op.spans.slice().reverse()){
        eq("adapt."+label+"."+k+".reverse_slice."+s.after_offset,text.slice(s.after_offset,s.after_offset+s.after.length),s.after);
        text=text.slice(0,s.after_offset)+s.before+text.slice(s.after_offset+s.after.length);
      }
    }
    eq("adapt."+label+".whole_inverse",text,adapt.before);
  }
  eq("contracts.additional",api.used_contracts.slice(papi.used_contracts.length+papi.declarations.length),api.additional_used);
  eq("contracts.total",api.declarations.length+api.used_contracts.length,220);
  eq("contracts.imported",api.counts.imported_used_contracts,api.used_contracts.length);
  eq("contracts.total_label",api.counts.total_complete_declarations,api.declarations.length+api.used_contracts.length);
  const parentThm=named(papi.declarations,"seventeen_high_eighteen_outer_fourteen_prior_three"),thm=named(api.declarations,"seventeen_high_eighteen_outer_fourteen_prior_transport");
  eq("original17.binders",thm.binders,parentThm.binders);eq("original17.args",thm.args,parentThm.args);
  eq("original17.whole_parent_first",thm.type,"("+parentThm.type+") ∧\n    SeventeenHighEighteenOuterFourteenPriorTransportData L W P J a r u v q h p g b c e f");
  eq("original17.parent_supplier_count",(thm.body.match(/have retained := seventeen_high_eighteen_outer_fourteen_prior_three/g)||[]).length,1);
  chk("original17.actual_prior_first",thm.body.includes("have prior := priorSupply bHigh aFirst bFirst aLast cLow")&&thm.body.includes("refine ⟨prior, ?_⟩"));
  chk("original17.noQ3_reused",thm.body.includes("exact False.elim (prior.2 three)"));
  chk("original17.same_joint_room",thm.body.includes("have joint := incoming.2.2 regularNine uOutZero vOutOne nextVFourteen kappa")&&thm.body.includes("have fullRoom := joint.2.2.1.2.1"));
  chk("original17.original_before",thm.body.includes("have original := before (n - 3) (by omega)")&&thm.body.includes("have index : 3 + (n - 3) = n := by omega"));
  chk("original17.only_twelve_transport",thm.body.indexOf("intro twelve")<thm.body.indexOf("have reentry := actual_entry_prior_twelve_reentry"));
  chk("original17.reentry_first",thm.body.includes("refine ⟨reentry, ?_⟩"));
  eq("original17.one_existing_transport",(thm.body.match(/reversed_h_to_existing_exit/g)||[]).length,1);
  chk("original17.same_original_j",thm.body.includes("W P q h p g u v (i + 2 * count - 6) (3 + k)")&&thm.body.includes("state exited beforeStart"));
  chk("original17.complete_system",thm.body.includes("rcases sameEntry.1 with")&&thm.body.includes("ctx au av endU endV mapU mapV"));
  chk("original17.same_high_count",thm.body.includes("supplied.2 count positive bounded walk eighteen")&&thm.body.includes("refine ⟨one, sameEntry, ?_⟩"));
  chk("original17.no_new_caller",!thm.binders.includes("bands")&&!thm.binders.includes("room")&&!thm.binders.includes("twelve"));
  const pblocks=P.blocks(pfull),blocks=P.blocks(full),publicBlocks=P.blocks(pub);
  eq("audit.public_inventory",[publicBlocks.length,publicBlocks.reduce((n,x)=>n+x.args.length,0),publicBlocks.filter(x=>clean(x.proof)==="exact Iff.rfl").length],[4,59,3]);
  eq("audit.full_arguments",[blocks.length,blocks.reduce((n,x)=>n+x.args.length,0)],[549,5806]);
  const rfl=blocks.filter(x=>/exact Iff\.rfl\s*$/.test(clean(x.proof))||/^(?:rfl|exact rfl)$/.test(clean(x.proof))).length;
  const prfl=pblocks.filter(x=>/exact Iff\.rfl\s*$/.test(clean(x.proof))||/^(?:rfl|exact rfl)$/.test(clean(x.proof))).length;
  eq("audit.terminal_rfl",[rfl,prfl],[316,313]);
  eq("audit.full_body_inventory",rfl+(papi.counts.full[2]-prfl),322);
  eq("audit.unique_queries",new Set(blocks.map(x=>x.query)).size,blocks.length);
  for(let n=0;n<pblocks.length;n++){
    eq("audit.parent."+n+".query",blocks[n].query,pblocks[n].query);
    eq("audit.parent."+n+".full_block",blocks[n].block,pblocks[n].block);
    eq("audit.parent."+n+".full_type",blocks[n].type,pblocks[n].type);
  }
  const publicDecls=api.declarations.filter(d=>!d.header.startsWith("private "));
  for(let n=0;n<publicDecls.length;n++){
    const d=publicDecls[n],b=publicBlocks[n],tail=blocks[pblocks.length+n];
    eq("audit.public."+n+".query",b.query,d.qualified);eq("audit.public."+n+".binders",b.binders,d.binders);
    eq("audit.public."+n+".args",b.args,d.args);
    eq("audit.public."+n+".type",b.type,d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔\n  ("+d.body+")":d.type);
    eq("audit.public."+n+".proof",clean(b.proof),d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" "));
    eq("audit.appended."+n+".full_block",tail.block,b.block);
    eq("audit.appended."+n+".full_query",tail.query,b.query);
  }
  const generated=Function(get("GENERATOR"))()(I);
  eq("generator.public",H.ident(generated.public),H.ident(pub));
  eq("generator.full",H.ident(generated.full),H.ident(full));
  eq("inverse.source.parts",inv.source.parts.map(x=>x.text).join(""),src);
  eq("inverse.parent.literal",inv.parent.body,parent);
  eq("inverse.parent.identity",inv.parent.source,H.ident(parent));
  eq("inverse.parent.unmodified",inv.parent.mutation,false);
  chk("inverse.audit.suffix",full.endsWith(inv.audit.appended_suffix));
  const trimmed=full.slice(0,-inv.audit.appended_suffix.length);
  eq("inverse.audit.forward",inv.audit.first_import.new+pfull.slice(inv.audit.first_import.old.length)+inv.audit.appended_suffix,full);
  eq("inverse.audit.reverse",inv.audit.first_import.old+trimmed.slice(inv.audit.first_import.new.length),pfull);
  eq("supply.parent.complete",supply.original17.parent,parentThm);eq("supply.selected.complete",supply.original17.selected,thm);
  eq("supply.no_new_caller",supply.original17.new_caller_premises,[]);
  for(const d of publicDecls.filter(d=>d.kind==="def")){
    const matches=supply.predicate_scopes.filter(x=>x.name===d.qualified);
    eq("supply.scoped."+d.name+".unique",matches.length,1);
    if(matches.length===1){eq("supply.scoped."+d.name+".binders",matches[0].binders,d.binders);eq("supply.scoped."+d.name+".whole_body",matches[0].complete_body,d.body);}
  }
  eq("supply.terminal_guards",supply.terminal_guards,api.scope.terminal_guards);
  eq("supply.outer_guards",supply.outer_guards,api.scope.outer_guards);
  eq("supply.conditional_guard",supply.conditional_guard,api.scope.conditional_guard);
  eq("supply.open",supply.retained_open,api.scope.open);
  const symbolic=JSON.parse(get("SYMBOLIC")),alternatives=named(api.declarations,"actual_entry_prior_alternatives"),reentry=named(api.declarations,"actual_entry_prior_twelve_reentry");
  eq("alternatives.symbolic.header",symbolic.alternatives.actual_premises,alternatives.header);
  eq("alternatives.symbolic.fullproof",symbolic.alternatives.full_proof,alternatives.body);
  eq("twelve.symbolic.header",symbolic.twelve.actual_premises,reentry.header);
  eq("twelve.symbolic.fullproof",symbolic.twelve.full_proof,reentry.body);
  eq("alternatives.after_parent",symbolic.alternatives.after_parent_exclusion,[8,12,17]);
  eq("alternatives.before_parent",symbolic.alternatives.before_parent_exclusion,[3,8,12,17]);
  chk("alternatives.actual_Q0",alternatives.body.includes("have nonzero : q (s - 5) ≠ 0 := by")&&alternatives.body.includes("intro zero"));
  chk("alternatives.zero_H12",alternatives.body.includes("have hFarTwelve : h (s - 5) = 12 := by omega"));
  chk("alternatives.zero_true_Q",alternatives.body.includes("have farQCell := actual_growing_cell W q (s - 5)")&&alternatives.body.includes("have actualDeepBack := deepQ.2"));
  chk("alternatives.H_domain",alternatives.body.includes("h (s - 4) = 1 ∨ h (s - 4) = 4 ∨ h (s - 4) = 9"));
  chk("alternatives.original_bits",alternatives.body.includes("have farQInBound := qBits (s - 5)")&&alternatives.body.includes("have farQBound := aq.2.2.1 (s - 5)"));
  for(const [name,span]of [
    ["Q12","(twelve : q (s - 5) = 12)"],
    ["same_entry","(entry : HighEighteenEntryPrecursorAt L W P a r u v q h p g s)"],
    ["original_band_scope","(bands : ∀ n, 3 ≤ n → n < s → GrowingCoupledNineAt W P q h p g n)"]
  ])chk("twelve.header."+name,reentry.header.includes(span));
  for(const [name,span]of [
    ["h4_owner","have hFour := _entryPorts.2.2.2.2.1"],
    ["q4_owner","have qFour := _entryPorts.2.2.2.2.2.2.2.2.1"],
    ["boundary8","by_cases firstBoundary : s = 8"],
    ["boundary9","by_cases secondBoundary : s = 9"],
    ["ten","have ten : 10 ≤ s := by"],
    ["deep_band","have deepBand := bands (s - 6) (by omega) (by omega)"],
    ["actual_Q9_alias","(q (s - 6) = 9 ∧ h (s - 5) = 2)"],
    ["actual_Q10","(q (s - 6) = 10 ∧ h (s - 5) = 4)"],
    ["farV6","have vFarSix : v (s - 5) = 6 := by omega"],
    ["farU12","have uFarTwelve : u (s - 5) = 12 := by omega"],
    ["farR16","have rFarSixteen : r (s - 5) = 16 := by omega"],
    ["A7_16","have aDeepValues : a (s - 6) = 7 ∨ a (s - 6) = 16 := by"],
    ["A_previous","have actualPreviousBack := previousA.2"],
    ["R_lower6","have rDeepLarge : 6 ≤ r (s - 6) := by"],
    ["Q1","have qDeepOne : q (s - 6) = 1 := by"],
    ["Q9Q10_R5","have rFive : r (s - 6) = 5 := by omega"],
    ["R9","have rDeepNine : r (s - 6) = 9 := by omega"],
    ["U9","have uDeepNine : u (s - 6) = 9 := by omega"],
    ["V0","have vDeepZero : v (s - 6) = 0 := by omega"],
    ["U_ordinary1","have uDeepInOne : carry u (s - 6) = 1 := by omega"],
    ["V_ordinary1","have vDeepInOne : carry v (s - 6) = 1 := by omega"],
    ["U_reflected1","have uDeepBackOne : carry u (W - (s - 6)) = 1 := by omega"],
    ["V_reflected0","have vDeepBackZero : carry v (W - (s - 6)) = 0 := by omega"],
    ["H_domain","have hDeepValues : h (s - 6) = 9 ∨ h (s - 6) = 12 ∨ h (s - 6) = 14 := by omega"],
    ["Q_previous","have actualPreviousQBack := previousQ.2"],
    ["H9","have hDeepNine : h (s - 6) = 9 := by"],
    ["P9","have pDeepNine : p (s - 6) = 9 := by omega"],
    ["actual_deep_UV","have deepUV := true_uv_at W u v q (s - 6) au av endU endV mapU mapV (by omega)"],
    ["actual_far_UV","have farUV := true_uv_at W u v q (s - 5) au av endU endV mapU mapV (by omega)"],
    ["RH_exact","have reentry : ReversedHNineAt W P q h p g u v (s - 6) := by"],
    ["Hout1","simpa only [deepNext] using hFarInOne"],
    ["Hout0","simpa only [deepNext] using hFarBackZero"],
    ["Pout0","simpa only [deepNext] using pFarInZero"],
    ["Pout1","simpa only [deepNext] using pFarBackOne"]
  ])chk("twelve.source."+name,reentry.body.includes(span));
  chk("twelve.boundary_before_band",reentry.body.indexOf("have ten :")<reentry.body.indexOf("have deepBand :="));
  chk("twelve.boundary_before_HP",reentry.body.indexOf("have ten :")<reentry.body.indexOf("have deepH :="));
  chk("twelve.lower_before_selection",reentry.body.indexOf("have rDeepLarge :")<reentry.body.indexOf("have qDeepOne :"));
  eq("twelve.actual_R5_aliases",(reentry.body.match(/have rFive : r \(s - 6\) = 5 := by omega/g)||[]).length,2);
  eq("twelve.true_UV_calls",(reentry.body.match(/:= true_uv_at/g)||[]).length,2);
  eq("symbolic.deep_Q_modes",symbolic.twelve.preceding_Q_modes,[1,9,10]);
  eq("symbolic.excluded_aliases",symbolic.twelve.excluded_by_actual_A_bound,[9,10]);
  eq("symbolic.A_modes",symbolic.twelve.actual_A_deep,[7,16]);
  eq("symbolic.actual_lower",symbolic.twelve.actual_R_lower,6);
  eq("symbolic.selected",symbolic.twelve.selected,{Q:1,R:9,U:9,V:0,H:9,P:9,U_ordinary:1,V_ordinary:1,U_reflected:1,V_reflected:0,H_out:[1,0],P_out:[0,1]});
  const state=named(api.declarations,"EighteenPriorTwelveReentryAt"),profile=named(api.declarations,"EighteenOuterFourteenPriorTransportAt");
  chk("state.physical_boundary",state.body.startsWith("10 ≤ s ∧ s - 6 + 6 = s ∧ 3 ≤ s - 6 ∧ s - 6 < s - 5 ∧"));
  chk("state.true_UV",state.body.includes("TrueUVAt W u v q (s - 5)")&&state.body.endsWith("ReversedHNineAt W P q h p g u v (s - 6)"));
  chk("endpoint.parent_first",profile.body.startsWith("EighteenOuterFourteenPriorRestrictionAt L b e q s ∧"));
  chk("endpoint.only_Q12",profile.body.includes("(q (s - 5) = 12 →"));
  chk("endpoint.full_transport",profile.body.endsWith("ReversedHExitData W P q h p g u v (s - 6) j)"));
  for(const name of ["true_uv_at","reversed_h_to_existing_exit"]){
    const d=named(api.used_contracts,name),matches=pblocks.filter(b=>b.query===d.qualified);
    eq("consumer.audit."+name+".unique",matches.length,1);
    if(matches.length===1){eq("consumer.audit."+name+".binders",matches[0].binders,d.binders);eq("consumer.audit."+name+".type",matches[0].type,d.type);}
  }
  const prefix=api.adapted_private[0],owner=owners.get(prefix.source_owner);
  if(typeof owner!=="string")throw Error("Missing prefix owner");
  chk("joint.literal_donor_prefix",owner.includes(prefix.literal_prefix));
  eq("joint.literal_prefix_occurrences",src.split(prefix.literal_prefix).length-1,2);
  eq("joint.literal_prefix_identity",H.ident(prefix.literal_prefix),prefix.literal_prefix_identity);
  const foundation=owners.get(api.primitive_carry.source.git_blob);
  if(typeof foundation!=="string")throw Error("Missing Foundation");
  eq("carry.namespace",api.primitive_carry.declared_namespace,"DecimalDigits");
  eq("carry.complete_recursive_span",foundation.slice(api.primitive_carry.offset_utf16,api.primitive_carry.end_utf16),api.primitive_carry.body);
  const pc=JSON.parse(get("PARENT_COMPLETE")),deps=JSON.parse(get("DEPENDENCIES"));
  eq("dependency.parent_peer_pending",deps.parent.independent_peer.status,"PENDING_AT_CONSTRUCTION");
  eq("dependency.parent_source",pc.selected.source,H.ident(parent));
  for(const m of pc.members)eq("dependency.parent_member."+m.path,H.ident(m.body),m.identity);
  eq("argument.topic_count",argument.topics.length,45);
  eq("argument.endpoint",argument.endpoint,named(api.declarations,"EighteenOuterFourteenPriorTransportAt").body);
  for(const obj of [api,inv,supply,argument,symbolic])eq("execution."+obj.schema+".native",obj.execution.native,0);
  return {
    schema:"p196.392.r454.source-data-report.v1",status:results.every(x=>x.pass)?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"CHANGES_REQUESTED_SOURCE_DATA",
    selected:{source:H.ident(src),public:H.ident(pub),full:H.ident(full),api:H.ident(get("API"))},
    counts:{checks:results.length,passed:results.filter(x=>x.pass).length,failed:results.filter(x=>!x.pass).length,mathematical_topics:argument.topics.length,own_declarations:api.declarations.length,used_contracts:api.used_contracts.length,imported_used_contracts:api.used_contracts.length,total_complete_declarations:api.declarations.length+api.used_contracts.length,input_records:M.inputs.length,public:[4,59,3],full:[549,5806,322],terminal_rfl:316},
    results,mathematical_topics:argument.topics,
    scope:"Executed JavaScript text/identity/API/inverse checks; mathematical source inspection is not Lean parsing, elaboration, kernel checking or native admission.",
    execution:{cloud_js:true,lean_parser:0,native:0,host:0,provider:0,ref:0,enumeration:0}
  };
};