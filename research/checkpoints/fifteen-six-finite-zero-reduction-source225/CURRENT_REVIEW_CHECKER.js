function reviewSource225(files,H) {
 const U=new Function(files["reference/ROOT_TYPE_SYNTAX_UTILITIES.js"]+"\nreturn {decls,telescope,balanced,compact,eraseScopedLiteralLets,leanTypeAST};")();
 const checks=[],check=(label,pass,detail={})=>checks.push({label,pass:!!pass,...detail}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const source=files["source/OneEightLow111FifteenSixFiniteZeroReduction.lean"],audit=files["source/OneEightLow111FifteenSixFiniteZeroReductionAudit.lean"];
 const parent=files["reference/OneEightLow111FifteenSixReduction.lean"],supplier=files["reference/OneEightLow111TripleNineFiniteRun.lean"];
 const name="same_matched_six_fifteen_current_six_finite_zero_reduction",prior="same_matched_six_fifteen_current_six_reduction",supplierName="same_matched_nine_triple_nine_has_finite_first_exit";
 const find=(s,n)=>{const x=U.decls(s).find(d=>d.name===n);if(!x)throw Error("Missing "+n);return x;},type=(s,n)=>U.telescope(find(s,n).header),ast=s=>U.leanTypeAST(U.eraseScopedLiteralLets(s));
 function norm(n,env={},next={n:0}) {
  if(n.atom!==undefined)return {atom:env[n.atom]??n.atom};
  if(n.op==="∀"||n.op==="∃"){const e={...env},bind=n.bind.map(x=>{const b="__bound"+next.n++;e[x]=b;return b;});return {op:n.op,bind,body:norm(n.body,e,next)};}
  if(n.op==="app"){const head=norm(n.head,env,next),args=n.args.map(x=>norm(x,env,next));return head.op==="app"?{op:"app",head:head.head,args:[...head.args,...args]}:{op:"app",head,args};}
  if(n.arg)return {op:n.op,arg:norm(n.arg,env,next)};return {op:n.op,left:norm(n.left,env,next),right:norm(n.right,env,next)};
 }
 const defs={},definitionPaths={};
 for(const [path,s] of Object.entries(files).filter(([p])=>p.endsWith(".lean")))for(const d of U.decls(s).filter(d=>d.kind==="def")){if(defs[d.name])continue;defs[d.name]={args:U.telescope(d.header).args,ast:ast(d.body)};definitionPaths[d.name]=path;}
 let fresh=0;
 function expand(n,env={},trail=[]){
  if(n.atom!==undefined)return env[n.atom]??n;
  if(n.op==="∀"||n.op==="∃"){const e={...env},bind=n.bind.map(x=>{const b="__expand"+fresh++;e[x]={atom:b};return b;});return {op:n.op,bind,body:expand(n.body,e,trail)};}
  if(n.op==="app"){
   const head=expand(n.head,env,trail),args=n.args.map(x=>expand(x,env,trail));
   if(head.atom&&defs[head.atom]){const key=head.atom,d=defs[key];if(trail.includes(key)||args.length!==d.args.length)throw Error("Recursive/arity template "+key);return expand(d.ast,Object.fromEntries(d.args.map((x,i)=>[x,args[i]])),[...trail,key]);}
   return head.op==="app"?{op:"app",head:head.head,args:[...head.args,...args]}:{op:"app",head,args};
  }
  if(n.arg)return {op:n.op,arg:expand(n.arg,env,trail)};return {op:n.op,left:expand(n.left,env,trail),right:expand(n.right,env,trail)};
 }
 const templates=JSON.parse(files["LITERAL_TEMPLATES.json"]);
 for(const [n,t] of Object.entries(templates)){
  const d=defs[n];check("template has complete source "+n,!!d,{source_path:definitionPaths[n]});check("template formal arity "+n,d.args.length===t.args.length);
  check("whole source-bound literal template "+n,same(norm(d.ast,Object.fromEntries(d.args.map((x,i)=>[x,"__param"+i]))),norm(ast(t.body),Object.fromEntries(t.args.map((x,i)=>[x,"__param"+i])))));
 }

 const st=type(source,name),at=type(audit,"literal_"+name),pt=type(parent,prior),ft=type(supplier,supplierName);
 check("source original18 arity",st.args.length===18);check("literal original18 arity",at.args.length===18);
 check("source whole original telescope exact",st.telescope===pt.telescope);check("literal same18 argument names",same(st.args,at.args));check("literal same group count",st.groups.length===at.groups.length);
 for(let i=0;i<st.groups.length;i++){
  const sg=st.groups[i].slice(1,-1),ag=at.groups[i].slice(1,-1),sc=sg.indexOf(":"),ac=ag.indexOf(":");
  check("literal binder names "+i,sg.slice(0,sc).trim()===ag.slice(0,ac).trim());
  check("full expanded literal binder "+i,same(norm(expand(ast(sg.slice(sc+1)))),norm(ast(ag.slice(ac+1)))));
 }
 check("full expanded literal result exact",same(norm(expand(ast(st.result))),norm(ast(at.result))));
 check("literal result no hidden named predicate",!Object.keys(templates).some(n=>new RegExp("\\b"+n+"\\b").test(at.result)));
 check("literal direct all18 arguments",U.compact(find(audit,"literal_"+name).body)===name+" "+st.args.join(" "));
 check("supplier original17 arity",ft.args.length===17);check("supplier common16 arguments same names",same(ft.args.slice(0,16),st.args.slice(0,16)));
 for(let i=0;i<ft.groups.length-1;i++){const split=g=>{const x=g.slice(1,-1),c=x.indexOf(":");return {names:x.slice(0,c).trim(),type:norm(ast(x.slice(c+1)))};};check("supplier unchanged common binder "+i,same(split(ft.groups[i]),split(st.groups[i])));}
 const stateGroup=ft.groups.at(-1).slice(1,-1),stateType=stateGroup.slice(stateGroup.indexOf(":")+1);
 check("supplier full state equals221 triple-nine state",same(norm(expand(ast("MatchedNineLow010TripleNine P U W L i"))),norm(ast(stateType))));
 check("supplier result exact same first exit",ft.result==="TripleNineFirstExit P U W L i");
 const oldDef=find(parent,"FifteenSixSuccessorReduction"),newDef=find(source,"FifteenSixFiniteZeroReduction");
 const oldLeaf="MatchedNineLow010TripleNine P U W L (j+1)",newLeaf="(MatchedNineLow010TripleNine P U W L (j+1) ∧\n        TripleNineFirstExit P U W L (j+1))";
 check("one exact old terminal leaf",oldDef.body.split(oldLeaf).length===2);check("one exact new same-index conjunction",newDef.body.split(newLeaf).length===2);
 check("whole result exact forward strengthening",oldDef.body.replace(oldLeaf,newLeaf)===newDef.body);check("whole result exact inverse",newDef.body.replace(newLeaf,oldLeaf)===oldDef.body);
 const delta=JSON.parse(files["EXACT_RESULT_STRENGTHENING.json"]);
 check("author delta whole old definition bound",oldDef.block===delta.parent_definition);check("author delta whole current definition bound",newDef.block===delta.current_definition);
 check("author delta only same leaf",delta.retained_zero_input===oldLeaf&&delta.added_consequence==="TripleNineFirstExit P U W L (j+1)");
 const proof=find(source,name).body,cp=U.compact(proof);
 check("one exact parent call18",cp.split(prior+" "+st.args.join(" ")).length===2);
 check("parent result and goal definitions only unfolded",proof.includes("dsimp only [FifteenSixSuccessorReduction] at previous")&&proof.includes("dsimp only [FifteenSixFiniteZeroReduction]"));
 const take=proof.match(/obtain ⟨([\s\S]+?)⟩ := previous/),give=proof.match(/refine ⟨([\s\S]+?),\?_⟩/);
 const taken=take[1].split(",").map(x=>x.trim()),given=give[1].split(",").map(x=>x.trim());
 check("same complete22 selected fields reassembled",same(taken.slice(0,-1),given)&&taken.length===23&&taken.at(-1)==="zeroCase");
 check("same nextBase witness position retained",taken[6]==="nextBase"&&given[6]==="nextBase");
 check("unchanged complete low011 alternative",proof.includes("rcases zeroCase baseZero with finiteLow011 | tripleNine")&&proof.includes("exact Or.inl finiteLow011"));
 check("same triple-nine data retained",proof.includes("obtain ⟨uSix,tFourteen,rNine,qNine,aOne,bZero,cOne,sameState⟩ := tripleNine")&&proof.includes("refine Or.inr ⟨uSix,tFourteen,rNine,qNine,aOne,bZero,cOne,sameState,?_⟩"));
 check("single exact same-index17 supplier application",cp.split(supplierName+" P U W L ((i+1)+1) hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR sameState").length===2);
 check("no additional local existence selection",!/\b(?:choose|Classical\.choose)\b/.test(proof));

 check("two exact source imports",same([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["OneEightLow111FifteenSixReduction","OneEightLow111TripleNineFiniteRun"]));
 check("literal only current module import",audit.startsWith("import OneEightLow111FifteenSixFiniteZeroReduction\n"));
 const query=s=>[...s.matchAll(/^#(check|print axioms) (.+)$/gm)].map(m=>[m[1],m[2]]);
 check("source two exact outputs",same(query(source),[["check",name],["print axioms",name]]));
 check("literal two exact outputs",same(query(audit),[["check","literal_"+name],["print axioms","literal_"+name]]));
 for(const [label,s] of [["source",source],["audit",audit]]){
  check(label+" balanced delimiters",U.balanced(s));check(label+" no proof escape",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(s.replace(/^#print axioms.*$/gm,"")));
  check(label+" only one public theorem",U.decls(s).filter(d=>d.kind==="theorem"&&!d.private).length===1);check(label+" no private supplier reproof",U.decls(s).filter(d=>d.private).length===0);
  check(label+" explicit synchronous elaboration",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"));
 }
 const h=JSON.parse(files["SOURCE_HANDOFF.json"]),p221=JSON.parse(files["reference/SOURCE221_INDEPENDENT_REVIEW.json"]),p223=JSON.parse(files["reference/SOURCE223_INDEPENDENT_REVIEW.json"]);
 check("exact candidate source pin",same(H.fingerprint(source),h.source));check("exact candidate literal pin",same(H.fingerprint(audit),h.full_literal_audit));
 check("221 genuine peer current source bound",same(H.fingerprint(parent),p221.candidate.approved_current_sources["draft/OneEightLow111FifteenSixReduction.lean"]));
 check("223 genuine peer current source bound",same(H.fingerprint(supplier),p223.candidate.source));
 check("223 genuine peer full audit bound",same(H.fingerprint(files["reference/OneEightLow111TripleNineFiniteRunAudit.lean"]),p223.candidate.full_literal_audit));
 check("221 peer author/reviewer distinct",p221.author==="/root/cap_continuation"&&p221.reviewer==="/root/uniform_gluing");
 check("223 peer author/reviewer distinct",p223.author==="/root/uniform_gluing"&&p223.reviewer==="/root");
 check("historical preparation native status retained",h.parent221.native_status_at_preparation==="IN_PROGRESS_NOT_ADMITTED"&&h.parent223.native_status_at_preparation==="NOT_STARTED");
 return {schema:"p196-independent225-current-source-checks-v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,scope:"Current225 composition, whole original18/full literal, source-bound15 templates and exact parent APIs. Author8 and old source/native suites were not rerun.",public_interfaces:{source:st,literal:at,supplier223:ft},execution:{native:0,old_source_suites:0,author_suite:0,provider_replay:0}};
}
return reviewSource225;