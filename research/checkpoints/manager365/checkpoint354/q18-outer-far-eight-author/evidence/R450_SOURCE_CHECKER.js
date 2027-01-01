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
  eq("source.imports",src.match(/^import [^\n]+/gm),["import P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry"]);
  eq("source.options",src.match(/^set_option [^\n]+/gm),["set_option autoImplicit false","set_option Elab.async false"]);
  const masked=R.maskLeanPreservingLength(src);
  eq("source.forbidden",masked.match(/\b(?:sorry|admit|by_contra|native_decide)\b|Nat\.find/g)||[],[]);
  const ns="Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight";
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
  eq("contracts.complete_parent",api.used_contracts.slice(papi.used_contracts.length),papi.declarations);
  for(const d of api.copied_private){
    const fresh=E.apiDecl(src,d.name,sourceId.git_blob),original=E.apiDecl(parent,d.name,H.ident(parent).git_blob);
    eq("copy."+d.name+".literal",fresh.declaration,original.declaration);
    eq("copy."+d.name+".record",d.declaration,original.declaration);
    eq("copy."+d.name+".identity",H.ident(d.declaration),d.identity);
    eq("copy."+d.name+".flag",d.literal,true);
  }
  for(const [label,adapt] of Object.entries(inv.adaptations)){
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
  const parentThm=named(papi.declarations,"seventeen_high_eighteen_outer_four_normal"),thm=named(api.declarations,"seventeen_high_eighteen_outer_four_far_eight");
  eq("original17.binders",thm.binders,parentThm.binders);
  eq("original17.args",thm.args,parentThm.args);
  eq("original17.whole_parent_first",thm.type,"("+parentThm.type+") ∧\n    SeventeenHighEighteenOuterFourFarEightData L W P J a r u v q h p g b c e f");
  eq("original17.parent_supplier_count",(thm.body.match(/have retained := seventeen_high_eighteen_outer_four_normal/g)||[]).length,1);
  chk("original17.first_before",thm.body.includes("have earlierBand := before (i + 2 * count - 7) (by omega)"));
  chk("original17.second_before",thm.body.includes("have farBand := before (i + 2 * count - 8) (by omega)")&&thm.body.includes("eLow backZero tOne earlierBand.1.1.1 farBand.1.1.1 bFour"));
  chk("original17.room_before_bands",thm.body.indexOf("have eight :")<thm.body.indexOf("have earlierBand :=")&&thm.body.indexOf("have eight :")<thm.body.indexOf("have farBand :="));
  chk("original17.same_count",thm.body.includes("supplied.2 count positive bounded walk eighteen")&&thm.body.includes("refine ⟨one, sameEntry, ?_⟩"));
  const pblocks=P.blocks(pfull),blocks=P.blocks(full),publicBlocks=P.blocks(pub);
  eq("audit.public_inventory",[publicBlocks.length,publicBlocks.reduce((n,x)=>n+x.args.length,0),publicBlocks.filter(x=>clean(x.proof)==="exact Iff.rfl").length],[3,37,2]);
  eq("audit.full_arguments",[blocks.length,blocks.reduce((n,x)=>n+x.args.length,0)],[536,5636]);
  const rfl=blocks.filter(x=>/exact Iff\.rfl\s*$/.test(clean(x.proof))||/^(?:rfl|exact rfl)$/.test(clean(x.proof))).length;
  const prfl=pblocks.filter(x=>/exact Iff\.rfl\s*$/.test(clean(x.proof))||/^(?:rfl|exact rfl)$/.test(clean(x.proof))).length;
  eq("audit.terminal_rfl",[rfl,prfl],[307,305]);
  eq("audit.full_body_inventory",rfl+(papi.counts.full[2]-prfl),313);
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
  const symbolic=JSON.parse(get("SYMBOLIC"));
  const fProof=named(api.declarations,"actual_five_seven_five_twelve_four_prior_bound");
  eq("F.symbolic.header",symbolic.F_bound.actual_premises,fProof.header);
  eq("F.symbolic.fullproof",symbolic.F_bound.full_proof,fProof.body);
  chk("F.actual_previous_reflected",fProof.body.includes("folded_carry_transition f J (n - 1)")&&fProof.body.includes("have actualPriorBack := prior.2"));
  chk("F.actual_window_room",fProof.binders.includes("(positive : 0 < n) (room : n + 5 < J)"));
  chk("F.first_crossing",fProof.body.includes("have earlier : f n = 4 ∨ f n = 13 := by omega"));
  chk("F.second_crossing",fProof.body.includes("have earlier : f n = 1 ∨ f n = 10 := by omega"));
  eq("F.exact_bound",fProof.type,"e n ≤ 14");
  const jointProof=named(api.declarations,"actual_entry_outer_four_one_b_four_impossible");
  chk("joint.actual_middle_flat",jointProof.body.includes("have middleFlat := _middle.2.2.1"));
  chk("joint.actual_two_G9",jointProof.binders.includes("(earlierBand : g (s - 4) = 9)")&&jointProof.binders.includes("(farBand : g (s - 5) = 9)"));
  chk("joint.actual_Ebound",jointProof.body.includes("have eDeepBound : e (s - 6) ≤ 14 := by"));
  chk("joint.actual_A0",jointProof.body.includes("have aDeepZero : a (s - 6) = 0 := by"));
  chk("joint.actual_Q0",jointProof.body.includes("have qFarZero : q (s - 5) = 0 := by"));
  chk("joint.actual_H12",jointProof.body.includes("have hFarTwelve : h (s - 5) = 12 := by omega"));
  chk("joint.true_final_Q",jointProof.body.includes("actual_growing_cell W q (s - 5)")&&jointProof.body.includes("folded_carry_transition q W (s - 6)")&&jointProof.body.includes("have actualDeepReflected := deepQ.2"));
  chk("joint.R14_retained",jointProof.body.includes("r (s - 5) = 9 ∨ r (s - 5) = 14 ∨"));
  chk("joint.no_extra_public_inlet",!thm.binders.includes("earlierBand")&&!thm.binders.includes("farBand")&&!thm.binders.includes("farBFour")&&!thm.binders.includes("tOne"));
  const foundation=owners.get(api.primitive_carry.source.git_blob);
  if(typeof foundation!=="string")throw Error("Missing Foundation");
  eq("carry.namespace",api.primitive_carry.declared_namespace,"DecimalDigits");
  eq("carry.complete_recursive_span",foundation.slice(api.primitive_carry.offset_utf16,api.primitive_carry.end_utf16),api.primitive_carry.body);
  const pc=JSON.parse(get("PARENT_COMPLETE")),deps=JSON.parse(get("DEPENDENCIES"));
  eq("dependency.parent_peer_pending",deps.parent.independent_peer.status,"PENDING_AT_CONSTRUCTION");
  eq("dependency.parent_source",pc.selected.source,H.ident(parent));
  for(const m of pc.members)eq("dependency.parent_member."+m.path,H.ident(m.body),m.identity);
  eq("argument.topic_count",argument.topics.length,34);
  eq("argument.endpoint",argument.endpoint,named(api.declarations,"EighteenOuterFourFarEightAt").body);
  for(const obj of [api,inv,supply,argument,symbolic])eq("execution."+obj.schema+".native",obj.execution.native,0);
  return {
    schema:"p196.392.r450.source-data-report.v1",status:results.every(x=>x.pass)?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"CHANGES_REQUESTED_SOURCE_DATA",
    selected:{source:H.ident(src),public:H.ident(pub),full:H.ident(full),api:H.ident(get("API"))},
    counts:{checks:results.length,passed:results.filter(x=>x.pass).length,failed:results.filter(x=>!x.pass).length,mathematical_topics:argument.topics.length,own_declarations:api.declarations.length,used_contracts:api.used_contracts.length,input_records:M.inputs.length,public:[3,37,2],full:[536,5636,313],terminal_rfl:307},
    results,mathematical_topics:argument.topics,
    scope:"Executed JavaScript text/identity/API/inverse checks; mathematical source inspection is not Lean parsing, elaboration, kernel checking or native admission.",
    execution:{cloud_js:true,lean_parser:0,native:0,host:0,provider:0,ref:0,enumeration:0}
  };
};