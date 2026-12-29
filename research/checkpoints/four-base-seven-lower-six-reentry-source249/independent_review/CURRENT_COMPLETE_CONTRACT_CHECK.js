function review249Contracts(U,makeStrictReview,ctx,H) {
  const S=makeStrictReview(U,ctx.definitions),rows=[],details=[];
  const add=(name,pass,detail)=>rows.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  function unaryAlpha(node,env={},depth=0){
    if(node.atom!==undefined)return {atom:env[node.atom]??node.atom};
    if(node.op==="∀"||node.op==="∃"){
      if(!node.bind.length)throw Error("Empty quantifier");
      const [first,...rest]=node.bind,label="$b"+depth;
      const tail=rest.length?{op:node.op,bind:rest,body:node.body}:node.body;
      return {op:node.op,bind:[label],body:unaryAlpha(tail,{...env,[first]:label},depth+1)};
    }
    if(node.op==="app")return {op:"app",head:unaryAlpha(node.head,env,depth),args:node.args.map(x=>unaryAlpha(x,env,depth))};
    if(node.arg)return {op:node.op,arg:unaryAlpha(node.arg,env,depth)};
    return {op:node.op,left:unaryAlpha(node.left,env,depth),right:unaryAlpha(node.right,env,depth)};
  }
  const norm=unaryAlpha,eqNodes=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
  const ex=t=>S.expanded(t),eq=(a,b)=>eqNodes(ex(a).ast,ex(b).ast);
  const get=(s,n)=>{const ds=U.decls(s).filter(d=>d.name===n);if(ds.length!==1)throw Error("Declaration uniqueness "+n);return ds[0];};
  const args=d=>S.binders(d.header).groups.flatMap(g=>g.names.map(name=>({name,type:g.type,delimiter:g.delimiter})));
  const names=["same_lower_six_zero_controlled_return","same_small_low110_four_six_eleven_base_seven_controlled_reentry"];
  const parents=[
    get(ctx.parent242,"same_lower_four_low010_has_finite_matched_exit"),
    get(ctx.parent248,"same_small_low110_four_six_eleven_base_two_exhaustive_refinement")
  ];
  for(let k=0;k<names.length;k++){
    const source=get(ctx.source,names[k]),literal=get(ctx.audit,"literal_"+names[k]),parent=parents[k];
    const a=args(source),b=args(literal),p=args(parent);
    add(names[k]+": exact17 explicit input positions",a.length===17&&b.length===17&&p.length===17&&a.every((x,i)=>x.name===b[i].name&&x.name===p[i].name&&x.delimiter==="("&&b[i].delimiter==="("&&p[i].delimiter==="("));
    for(let i=0;i<a.length;i++){
      add(names[k]+": whole literal input "+a[i].name,eq(a[i].type,b[i].type));
      if(k===1||i<16)add(names[k]+": unchanged supplier phase input "+a[i].name,eq(a[i].type,p[i].type));
    }
    const sa=ex(S.binders(source.header).result),la=ex(S.binders(literal.header).result),pa=ex(S.binders(parent.header).result);
    add(names[k]+": complete expanded literal result",eqNodes(sa.ast,la.ast));
    if(k===1)add(names[k]+": entire248 result as first conjunct",sa.ast.op==="∧"&&eqNodes(sa.ast.left,pa.ast));
    else {
      add(names[k]+": entry returned unchanged",sa.ast.op==="∧"&&eqNodes(sa.ast.left,ex(a[16].type).ast));
      add(names[k]+": exact controlled return",sa.ast.op==="∧"&&eqNodes(sa.ast.right,ex("LowerSixControlledReturn P U W L i").ast));
    }
    add(names[k]+": exact fully applied literal call",U.compact(literal.body)==="by exact "+names[k]+" "+a.map(x=>x.name).join(" "));
    const residual=new Set();
    function walk(n){if(n.atom&&S.templates[n.atom])residual.add(n.atom);if(n.op==="app"){walk(n.head);n.args.forEach(walk);}else if(n.body)walk(n.body);else if(n.arg)walk(n.arg);else if(n.left){walk(n.left);walk(n.right);}}
    walk(la.ast);
    add(names[k]+": no project predicate hidden in full literal result",residual.size===0,{residual:[...residual]});
    details.push({name:names[k],arguments:a.map(x=>x.name),source_header:source.header,literal_header_fingerprint:H.fingerprint(literal.header),supplier_header:parent.header,source_expansions:[...new Set(sa.expansions)].sort(),source_result_ast_fingerprint:H.fingerprint(JSON.stringify(norm(sa.ast))),literal_result_ast_fingerprint:H.fingerprint(JSON.stringify(norm(la.ast)))});
  }
  function preservedExistential(name,oldName,count) {
    const current=get(ctx.source,name),old=get(ctx.parent248,oldName);
    let n=norm(ex(current.body).ast),o=norm(ex(old.body).ast),bindings=[];
    for(let i=0;i<count;i++){
      add(name+": same existential binder "+i,n.op==="∃"&&o.op==="∃"&&JSON.stringify(n.bind)===JSON.stringify(o.bind));
      bindings.push(n.bind);n=n.body;o=o.body;
    }
    add(name+": complete retained body under SAME selected binders",n.op==="∧"&&JSON.stringify(n.left)===JSON.stringify(o));
    return {name,oldName,bindings,retained_body_fingerprint:H.fingerprint(JSON.stringify(n.left)),old_body_fingerprint:H.fingerprint(JSON.stringify(o)),guard_ast:n.right};
  }
  const witnessPreservation=[
    preservedExistential("BaseTwoExhaustiveFiniteReturnWithSevenReentry","BaseTwoExhaustiveFiniteReturn",2),
    preservedExistential("LowerFourFirstMatchedExitWithBaseTwoSevenReentry","LowerFourFirstMatchedExitWithBaseTwoExhaustive",1)
  ];
  add("controlled return retains immediate boundary OR lower-nine frame and existing finite consumer",
    eq("LowerSixControlledReturn P U W L i",
       "LowerFourMatchedExit P U W L i ∨ (U (i+1)=9 ∧ LowerFourRunState P U W L (i+1) ∧ LowerFourFirstMatchedExit P U W L (i+1))"));
  add("generic input is exact current Lower6/R0 frame",
    eq(args(get(ctx.source,names[0]))[16].type,"LowerSixZeroReentryEntry P U W L i"));
  const wrapper=ex(S.binders(get(ctx.source,names[1]).header).result).ast;
  const old247=ex(S.binders(get(ctx.parent247,"same_small_low110_four_six_eleven_base_two_middle_refinement").header).result).ast;
  add("entire247 caller retained through whole248 parent",wrapper.op==="∧"&&wrapper.left.op==="∧"&&eqNodes(wrapper.left.left,old247));
  return {schema:"p196-source249-current-independent-whole-contracts-v1",
    normalization:{capture_avoiding_definition_expansion:true,alpha_renaming:true,grouped_quantifiers_to_unary:true,parenthesis_and_application_notation:true,arithmetic_normalization:false,logical_simplification:false},
    definitions:ctx.definitions.map(d=>({name:d.name,source_path:d.source_path,whole_source:d.whole_source,header:d.header,body:d.body})),
    rows,total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),
    interfaces:details,witness_preservation:witnessPreservation,native_or_old_suite_execution:0};
}