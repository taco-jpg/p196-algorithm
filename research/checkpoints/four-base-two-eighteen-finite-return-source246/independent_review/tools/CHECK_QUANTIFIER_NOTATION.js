return function compareGroupedQuantifierNotation(input) {
  const U=new Function(input.type_utilities+";return {decls,telescope,leanTypeAST,eraseScopedLiteralLets};")();
  const current=U.decls(input.source),audits=U.decls(input.audit);
  const keys=["ancestor_ports","phase_source","source228","source242","source244","lower_source"];
  const defs=keys.flatMap(k=>U.decls(input[k]).filter(d=>d.kind==="def")).concat(current.filter(d=>d.kind==="def"));
  const S=new Function(input.strict_utilities+";return makeStrictReview;")()(U,defs);
  function unaryCanonical(ast,env={},depth=0) {
    if(ast.atom!==undefined)return {atom:env[ast.atom]??ast.atom};
    if(ast.op==="∀"||ast.op==="∃"){
      const bind=(i,scope,d)=>{
        if(i===ast.bind.length)return unaryCanonical(ast.body,scope,d);
        const name="$u"+d;
        return {op:ast.op,bind:[name],body:bind(i+1,{...scope,[ast.bind[i]]:name},d+1)};
      };
      return bind(0,env,depth);
    }
    if(ast.op==="app")return {op:"app",head:unaryCanonical(ast.head,env,depth),args:ast.args.map(x=>unaryCanonical(x,env,depth))};
    if(ast.arg)return {op:ast.op,arg:unaryCanonical(ast.arg,env,depth)};
    return {op:ast.op,left:unaryCanonical(ast.left,env,depth),right:unaryCanonical(ast.right,env,depth)};
  }
  const comparisons=[];
  for(const p of current.filter(d=>d.kind==="theorem"&&!d.private)){
    const a=audits.find(x=>x.name==="literal_"+p.name);
    const c=S.compare(U.telescope(p.header).result,U.telescope(a.header).result);
    const sa=unaryCanonical(c.source_ast),aa=unaryCanonical(c.literal_ast);
    comparisons.push({id:p.name+".whole_result",pass:JSON.stringify(sa)===JSON.stringify(aa),
      prior_grouping_comparison:c.pass,source_expanded_definitions:[...new Set(c.source_expansions)],
      literal_project_expansions:c.literal_expansions,source_ast_characters:JSON.stringify(sa).length,
      literal_ast_characters:JSON.stringify(aa).length});
  }
  return {schema:"p196-source246-unary-quantifier-full-result-comparisons-v1",
    scope:"Only two previously unresolved whole results;66 passing prior observations retained without rerun.",
    normalization:"Curried grouped forall/exists binders with capture-safe alpha renaming only. No arithmetic simplification, conjunction reassociation or candidate edit.",
    comparisons,passed:comparisons.filter(x=>x.pass).length,total:comparisons.length,
    failures:comparisons.filter(x=>!x.pass),native_execution:0,author_or_old_suites:0};
};