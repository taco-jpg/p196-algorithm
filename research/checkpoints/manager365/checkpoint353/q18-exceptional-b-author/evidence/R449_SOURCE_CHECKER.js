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
  eq("source.imports",src.match(/^import [^\n]+/gm),["import P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry"]);
  eq("source.options",src.match(/^set_option [^\n]+/gm),["set_option autoImplicit false","set_option Elab.async false"]);
  const masked=R.maskLeanPreservingLength(src);
  eq("source.forbidden",masked.match(/\b(?:sorry|admit|by_contra|native_decide)\b|Nat\.find/g)||[],[]);
  const ns="Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry";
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
  const oldProof=named(papi.declarations,"actual_entry_outer_zero_zero_normal_exclusion").body;
  const prefix=oldProof.slice(0,oldProof.indexOf("  have bEarlierZero"));
  eq("adapted_prefix.record",api.adapted_proof_prefix.prefix,prefix);
  eq("adapted_prefix.identity",api.adapted_proof_prefix.identity,H.ident(prefix));
  chk("adapted_prefix.literal_selected",named(api.declarations,"actual_entry_outer_four_one_b_nine_impossible").body.startsWith(prefix));
  const parentThm=named(papi.declarations,"seventeen_high_eighteen_outer_four_entry"),thm=named(api.declarations,"seventeen_high_eighteen_outer_four_normal");
  eq("original17.binders",thm.binders,parentThm.binders);
  eq("original17.args",thm.args,parentThm.args);
  eq("original17.whole_parent_first",thm.type,"("+parentThm.type+") ∧\n    SeventeenHighEighteenOuterFourNormalData L W P J a r u v q h p g b c e f");
  eq("original17.parent_supplier_count",(thm.body.match(/have retained := seventeen_high_eighteen_outer_four_entry/g)||[]).length,1);
  chk("original17.original_before",thm.body.includes("have earlierBand := before (i + 2 * count - 7) (by omega)")&&thm.body.includes("eLow backZero tOne earlierBand.1.1.1"));
  chk("original17.same_count",thm.body.includes("supplied.2 count positive bounded walk eighteen")&&thm.body.includes("refine ⟨one, sameEntry, ?_⟩"));
  const pblocks=P.blocks(pfull),blocks=P.blocks(full),publicBlocks=P.blocks(pub);
  eq("audit.public_inventory",[publicBlocks.length,publicBlocks.reduce((n,x)=>n+x.args.length,0),publicBlocks.filter(x=>clean(x.proof)==="exact Iff.rfl").length],[3,37,2]);
  eq("audit.full_arguments",[blocks.length,blocks.reduce((n,x)=>n+x.args.length,0)],[533,5599]);
  const rfl=blocks.filter(x=>/exact Iff\.rfl\s*$/.test(clean(x.proof))||/^(?:rfl|exact rfl)$/.test(clean(x.proof))).length;
  const prfl=pblocks.filter(x=>/exact Iff\.rfl\s*$/.test(clean(x.proof))||/^(?:rfl|exact rfl)$/.test(clean(x.proof))).length;
  eq("audit.terminal_rfl",[rfl,prfl],[305,303]);
  eq("audit.full_body_inventory",rfl+(papi.counts.full[2]-prfl),311);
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
  const partial=get("PARTIAL"),patch=inv.partial.exact_replacement;
  eq("inverse.partial.before_slice",partial.slice(patch.offset_utf16,patch.offset_utf16+patch.before.length),patch.before);
  eq("inverse.partial.after_slice",src.slice(patch.offset_utf16,patch.offset_utf16+patch.after.length),patch.after);
  eq("inverse.partial.forward",partial.slice(0,patch.offset_utf16)+patch.after+partial.slice(patch.offset_utf16+patch.before.length),src);
  eq("inverse.partial.reverse",src.slice(0,patch.offset_utf16)+patch.before+src.slice(patch.offset_utf16+patch.after.length),partial);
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
  const cell=z=>z.x<=18&&[z.l,z.h,z.lo,z.bi].every(x=>Number.isInteger(x)&&0<=x&&x<=1)&&z.lo===Math.floor((z.x+z.l)/10)&&z.h===Math.floor((z.x+z.bi)/10)&&z.y+10*(z.lo+z.h)===2*z.x+z.l+z.bi;
  const symbolic=JSON.parse(get("SYMBOLIC"));
  for(const [k,z] of Object.entries(symbolic.omitted_R14.same_adjacent_scalar_cells))chk("withdrawn_R14.counter_cell."+k,cell(z),z);
  chk("withdrawn_R14.kept_selected",src.includes("r (s - 5) = 9 ∨ r (s - 5) = 14 ∨")&&src.includes("a (s - 6) = 0 ∨ a (s - 6) = 5 ∨"));
  const fProof=named(api.declarations,"actual_zero_seven_seven_five_twelve_four_impossible");
  eq("F.symbolic.header",symbolic.F_obstruction.actual_premises,fProof.header);
  eq("F.symbolic.fullproof",symbolic.F_obstruction.full_proof,fProof.body);
  chk("F.actual_previous_reflected",fProof.body.includes("folded_carry_transition f J (n - 1)")&&fProof.body.includes("have actualPriorBack := prior.2"));
  chk("F.actual_window_room",fProof.binders.includes("(positive : 0 < n) (room : n + 5 < J)"));
  chk("F.first_crossing",fProof.body.includes("have earlier : f n = 6 ∨ f n = 15 := by omega"));
  chk("F.second_crossing",fProof.body.includes("have earlier : f n = 3 ∨ f n = 12 := by omega"));
  const jointProof=named(api.declarations,"actual_entry_outer_four_one_b_nine_impossible");
  chk("joint.actual_middle_flat",jointProof.body.includes("have middleFlat := _middle.2.2.1"));
  chk("joint.actual_G9",jointProof.binders.includes("(earlierBand : g (s - 4) = 9)"));
  chk("joint.actual_E0",jointProof.body.includes("have eDeepZero : e (s - 6) = 0 := by"));
  chk("joint.same_F_map",jointProof.body.includes("apply actual_zero_seven_seven_five_twelve_four_impossible J f e (s - 6)\n    af endF"));
  chk("joint.no_extra_pred",!thm.binders.includes("earlierBand")&&!thm.binders.includes("farBNine")&&!thm.binders.includes("tOne"));
  const foundation=owners.get(api.primitive_carry.source.git_blob);
  if(typeof foundation!=="string")throw Error("Missing Foundation");
  eq("carry.namespace",api.primitive_carry.declared_namespace,"DecimalDigits");
  eq("carry.complete_recursive_span",foundation.slice(api.primitive_carry.offset_utf16,api.primitive_carry.end_utf16),api.primitive_carry.body);
  const pc=JSON.parse(get("PARENT_PEER_COMPLETE")),pd=JSON.parse(get("PARENT_PEER_DECISION")),pr=JSON.parse(get("PARENT_PEER_RECEIPT"));
  eq("dependency.parent_peer_status",pd.status,"PASS_INDEPENDENT_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
  for(const m of pc.members)eq("dependency.peer_member."+m.path,H.ident(m.body),m.identity);
  chk("dependency.parent_peer_source",get("PARENT_PEER_DECISION").includes(H.ident(parent).git_blob));
  eq("argument.topic_count",argument.topics.length,36);
  eq("argument.endpoint",argument.endpoint,named(api.declarations,"EighteenOuterFourNormalFarBAt").body);
  for(const obj of [api,inv,supply,argument,symbolic])eq("execution."+obj.schema+".native",obj.execution.native,0);
  return {
    schema:"p196.392.r449.source-data-report.v1",status:results.every(x=>x.pass)?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"CHANGES_REQUESTED_SOURCE_DATA",
    selected:{source:H.ident(src),public:H.ident(pub),full:H.ident(full),api:H.ident(get("API"))},
    counts:{checks:results.length,passed:results.filter(x=>x.pass).length,failed:results.filter(x=>!x.pass).length,mathematical_topics:argument.topics.length,own_declarations:api.declarations.length,used_contracts:api.used_contracts.length,input_records:M.inputs.length,public:[3,37,2],full:[533,5599,311],terminal_rfl:305},
    results,mathematical_topics:argument.topics,
    scope:"Executed JavaScript text/identity/API/inverse checks; mathematical source inspection is not Lean parsing, elaboration, kernel checking or native admission.",
    execution:{cloud_js:true,lean_parser:0,native:0,host:0,provider:0,ref:0,enumeration:0}
  };
};