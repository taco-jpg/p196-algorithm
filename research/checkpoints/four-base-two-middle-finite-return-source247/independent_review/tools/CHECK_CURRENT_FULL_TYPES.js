function reviewCurrent247FullTypes(input){
 const U=new Function(input.type_utilities+";return {decls,telescope,leanTypeAST,eraseScopedLiteralLets};")();
 const keys=["ancestor_ports","phase_source","source228","source242","source244","lower_source"],current=U.decls(input.source),audit=U.decls(input.audit);
 const defs=keys.flatMap(k=>U.decls(input[k]).filter(x=>x.kind==="def")).concat(current.filter(x=>x.kind==="def"));
 const S=new Function(input.strict_utilities+";return makeStrictReview;")()(U,defs);
 const unary=(ast,env={},depth=0)=>{
  if(ast.atom!==undefined)return{atom:env[ast.atom]??ast.atom};
  if(ast.op==="∀"||ast.op==="∃"){
   const bind=(i,scope,d)=>{if(i===ast.bind.length)return unary(ast.body,scope,d);const name="$u"+d;return{op:ast.op,bind:[name],body:bind(i+1,{...scope,[ast.bind[i]]:name},d+1)};};return bind(0,env,depth);
  }
  if(ast.op==="app")return{op:"app",head:unary(ast.head,env,depth),args:ast.args.map(x=>unary(x,env,depth))};
  if(ast.arg)return{op:ast.op,arg:unary(ast.arg,env,depth)};
  return{op:ast.op,left:unary(ast.left,env,depth),right:unary(ast.right,env,depth)};
 };
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b),rows=[],record=(name,pass,evidence={})=>rows.push({name,pass:!!pass,...evidence});
 const flat=h=>S.binders(h).groups.flatMap(g=>g.names.map(name=>({name,type:g.type,delimiter:g.delimiter})));
 const pubs=current.filter(x=>x.kind==="theorem"&&!x.private);
 record("exact two current public declarations",pubs.length===2);record("exact two full literal declarations",audit.length===2&&audit.every(x=>x.kind==="theorem"));
 for(const pub of pubs){const lit=audit.find(x=>x.name==="literal_"+pub.name);record(pub.name+".literal present",!!lit);if(!lit)continue;const aa=flat(pub.header),bb=flat(lit.header);record(pub.name+".full17",aa.length===17&&bb.length===17);for(let i=0;i<aa.length;i++){const r=S.compare(aa[i].type,bb[i]?.type??"MISSING");record(pub.name+".input"+i,aa[i].name===bb[i]?.name&&aa[i].delimiter===bb[i]?.delimiter&&equal(unary(r.source_ast),unary(r.literal_ast)),{argument:aa[i].name,project_expansions:[...new Set(r.source_expansions)]});}
 const r=S.compare(U.telescope(pub.header).result,U.telescope(lit.header).result);record(pub.name+".whole result",equal(unary(r.source_ast),unary(r.literal_ast)),{project_expansions:[...new Set(r.source_expansions)],literal_project_expansions:r.literal_expansions});
 record(pub.name+".complete literal application",lit.body.replace(/\s+/g," ").trim()==="by exact "+pub.name+" "+aa.map(x=>x.name).join(" "));
 }
 const wrapper=pubs.find(x=>x.name==="same_small_low110_four_six_eleven_base_two_middle_refinement"),parent=U.decls(input.source244).find(x=>x.name==="same_small_low110_four_six_eleven_base_two_refinement");
 const wa=unary(S.expanded(U.telescope(wrapper.header).result).ast),pa=unary(S.expanded(U.telescope(parent.header).result).ast);
 record("entire original244 result retained as first conjunct",wa.op==="∧"&&equal(wa.left,pa));
 const w=flat(wrapper.header),p=flat(parent.header);record("same complete17 original parent callers",w.length===p.length&&p.length===17);
 for(let i=0;i<p.length;i++){const r=S.compare(w[i].type,p[i].type);record("original244 caller"+i,w[i].name===p[i].name&&w[i].delimiter===p[i].delimiter&&equal(unary(r.source_ast),unary(r.literal_ast)));}
 const body=ast=>{while(ast.op==="∃")ast=ast.body;return ast;},first=(ast,n)=>{const out=[];for(let i=0;i<n-1;i++){if(ast.op!=="∧")throw Error("Short conjunction");out.push(ast.left);ast=ast.right;}out.push(ast);return out;};
 const old=first(body(unary(S.expanded("LowerHeadTenReturn P U W k").ast)),6),later=first(body(unary(S.expanded("LowerOneMiddleFiniteReturn P U W L k").ast)),7).slice(0,6);
 for(let i=0;i<6;i++)record("exact accepted later witness field"+i,equal(old[i],later[i]));
 const oldFirst=first(body(unary(S.expanded("LowerFourFirstMatchedExitWithBaseTwo P U W L start").ast)),6).slice(0,5),newFirst=first(body(unary(S.expanded("LowerFourFirstMatchedExitWithBaseTwoMiddle P U W L start").ast)),6).slice(0,5);
 for(let i=0;i<5;i++)record("exact original first witness field"+i,equal(oldFirst[i],newFirst[i]));
 return{schema:"p196-root797-source247-independent-full-type-review-v1",status:rows.every(x=>x.pass)?"PASS_CURRENT_SOURCE_ONLY":"CURRENT_FINDING",rows,total:rows.length,passed:rows.filter(x=>x.pass).length,failures:rows.filter(x=>!x.pass),template_definitions:Object.keys(S.templates),normalization:"Capture-safe alias expansion, exact syntax tree comparison and unary quantifier alpha normalization only; no arithmetic simplification or candidate change.",old_suites_rerun:0,author_suite_rerun:0,native_execution:0};
}
