function review248Contracts(U, makeStrictReview, ctx, H) {
  const S=makeStrictReview(U,ctx.definitions),rows=[],details=[];
  const add=(name,pass,detail)=>rows.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  function unaryAlpha(node,env={},depth=0) {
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
  const normalized=x=>unaryAlpha(x),eqNodes=(a,b)=>JSON.stringify(normalized(a))===JSON.stringify(normalized(b));
  const ex=t=>S.expanded(t),eq=(a,b)=>eqNodes(ex(a).ast,ex(b).ast);
  const get=(s,n)=>{const d=U.decls(s).filter(d=>d.name===n);if(d.length!==1)throw Error("Declaration uniqueness "+n);return d[0];};
  const argumentsOf=d=>S.binders(d.header).groups.flatMap(g=>g.names.map(name=>({name,type:g.type,delimiter:g.delimiter})));
  const names=["same_base_two_lower_one_exhaustive_return","same_small_low110_four_six_eleven_base_two_exhaustive_refinement"];
  const parentNames=["same_base_two_lower_one_sixteen_seventeen_return","same_small_low110_four_six_eleven_base_two_middle_refinement"];
  for(let k=0;k<names.length;k++){
    const source=get(ctx.source,names[k]),literal=get(ctx.audit,"literal_"+names[k]),parent=get(ctx.parent247,parentNames[k]);
    const a=argumentsOf(source),b=argumentsOf(literal),p=argumentsOf(parent);
    add(names[k]+": exact17 explicit caller names and positions",a.length===17&&b.length===17&&p.length===17&&a.every((x,i)=>x.name===b[i].name&&x.name===p[i].name&&x.delimiter==="("&&b[i].delimiter==="("&&p[i].delimiter==="("));
    for(let i=0;i<a.length;i++){
      add(names[k]+": complete literal input "+a[i].name,eq(a[i].type,b[i].type));
      add(names[k]+": unchanged247 input "+a[i].name,eq(a[i].type,p[i].type));
    }
    const sa=ex(S.binders(source.header).result),la=ex(S.binders(literal.header).result),pa=ex(S.binders(parent.header).result);
    add(names[k]+": complete expanded literal result",eqNodes(sa.ast,la.ast));
    add(names[k]+": entire247 result as first conjunct",sa.ast.op==="∧"&&eqNodes(sa.ast.left,pa.ast));
    add(names[k]+": exact fully applied literal call",U.compact(literal.body)==="by exact "+names[k]+" "+a.map(x=>x.name).join(" "));
    const residual=new Set(),walk=node=>{if(node.atom&&S.templates[node.atom])residual.add(node.atom);if(node.op==="app"){walk(node.head);node.args.forEach(walk);}else if(node.body)walk(node.body);else if(node.arg)walk(node.arg);else if(node.left){walk(node.left);walk(node.right);}};
    walk(la.ast);
    add(names[k]+": no unexpanded project predicate in literal result",residual.size===0,{residual:[...residual]});
    details.push({name:names[k],arguments:a.map(x=>x.name),source_header:source.header,literal_header_fingerprint:H.fingerprint(literal.header),parent_header:parent.header,source_expansions:[...new Set(sa.expansions)].sort(),source_result_ast_fingerprint:H.fingerprint(JSON.stringify(normalized(sa.ast))),literal_result_ast_fingerprint:H.fingerprint(JSON.stringify(normalized(la.ast))),ast_source:normalized(sa.ast),ast_literal:normalized(la.ast)});
  }
  const wrapper=ex(S.binders(get(ctx.source,names[1]).header).result).ast;
  const parent244=ex(S.binders(get(ctx.parent244,"same_small_low110_four_six_eleven_base_two_refinement").header).result).ast;
  add("caller retains entire244 result inside exact247 parent",wrapper.op==="∧"&&wrapper.left.op==="∧"&&eqNodes(wrapper.left.left,parent244));
  return {schema:"p196-source248-current-independent-complete-contracts-v1",normalization:{capture_avoiding_definition_expansion:true,alpha_renaming:true,grouped_quantifiers_to_unary:true,parenthesis_and_application_notation:true,arithmetic_normalization:false,logical_simplification:false},definitions:ctx.definitions.map(d=>({name:d.name,source_path:d.source_path,whole_source:d.whole_source,header:d.header,body:d.body})),rows,total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),interfaces:details,native_or_historical_suite_execution:0};
}