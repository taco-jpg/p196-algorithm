return function reviewCurrent246Types(input) {
  const U=new Function(input.type_utilities+";return {decls,telescope,leanTypeAST,eraseScopedLiteralLets};")();
  const current=U.decls(input.source), audits=U.decls(input.audit);
  const referenceKeys=["ancestor_ports","phase_source","source228","source242","source244","lower_source"];
  const defs=referenceKeys.flatMap(k=>U.decls(input[k]).filter(d=>d.kind==="def")).concat(current.filter(d=>d.kind==="def"));
  const S=new Function(input.strict_utilities+";return makeStrictReview;")()(U,defs);
  const observations=[];
  const record=(id,pass,evidence={})=>observations.push({id,pass,...evidence});
  const flat=h=>S.binders(h).groups.flatMap(g=>g.names.map(name=>({name,type:g.type,delimiter:g.delimiter})));
  const pubs=current.filter(d=>d.kind==="theorem"&&!d.private);
  record("two_current_public_endpoints",pubs.length===2);
  record("two_complete_literal_endpoints",audits.length===2&&audits.every(x=>x.kind==="theorem"));
  for(const p of pubs) {
    const a=audits.find(x=>x.name==="literal_"+p.name);
    record(p.name+".literal_exists",!!a);if(!a)continue;
    const ps=flat(p.header),as=flat(a.header);
    record(p.name+".full17",ps.length===17&&as.length===17,{source:ps.length,audit:as.length});
    for(let i=0;i<ps.length;i++) {
      const c=S.compare(ps[i].type,as[i]?.type??"MISSING");
      record(p.name+".input."+i,ps[i].name===as[i]?.name&&ps[i].delimiter===as[i]?.delimiter&&c.pass,
       {source_name:ps[i].name,audit_name:as[i]?.name,expanded_definitions:[...new Set(c.source_expansions)]});
    }
    const c=S.compare(U.telescope(p.header).result,U.telescope(a.header).result);
    record(p.name+".whole_result",c.pass,{expanded_definitions:[...new Set(c.source_expansions)],literal_project_expansions:c.literal_expansions});
    const expected="by exact "+p.name+" "+ps.map(x=>x.name).join(" ");
    record(p.name+".literal_exact_application",a.body.replace(/\s+/g," ").trim()===expected);
  }
  const wrapper=pubs.find(p=>p.name==="same_small_low110_four_six_eleven_base_two_eighteen_refinement");
  const parent=U.decls(input.source244).find(p=>p.name==="same_small_low110_four_six_eleven_base_two_refinement");
  const w=S.expanded(U.telescope(wrapper.header).result).ast;
  const prior=S.expanded(U.telescope(parent.header).result).ast;
  record("wrapper_entire_parent_left_conjunct",w.op==="∧"&&JSON.stringify(w.left)===JSON.stringify(prior));
  const wp=flat(wrapper.header),pp=flat(parent.header);
  for(let i=0;i<pp.length;i++)record("wrapper_parent_input."+i,
    wp[i].name===pp[i].name&&S.compare(wp[i].type,pp[i].type).pass);
  function existentialBody(ast){while(ast.op==="∃")ast=ast.body;return ast;}
  function firstFields(ast,n){const out=[];for(let i=0;i<n-1;i++){if(ast.op!=="∧")throw Error("Short conjunction");out.push(ast.left);ast=ast.right;}out.push(ast);return out;}
  const oldBody=existentialBody(S.expanded("LowerHeadTenReturn P U W k").ast);
  const newBody=existentialBody(S.expanded("LowerOneEighteenFiniteReturn P U W L k").ast);
  const oldFields=firstFields(oldBody,6),newFields=firstFields(newBody,7).slice(0,6);
  for(let i=0;i<6;i++)record("same_later_finite_return_field."+i,JSON.stringify(oldFields[i])===JSON.stringify(newFields[i]));
  return {schema:"p196-source246-current-independent-full-type-comparisons-v1",
    status:observations.every(x=>x.pass)?"PASS_CURRENT_TYPES_SOURCE_ONLY":"CURRENT_FINDING",
    current_source_unchanged:true,observations,passed:observations.filter(x=>x.pass).length,
    total:observations.length,failures:observations.filter(x=>!x.pass),
    author_suite_executed:false,old_suite_executed:false,native_execution:0};
};