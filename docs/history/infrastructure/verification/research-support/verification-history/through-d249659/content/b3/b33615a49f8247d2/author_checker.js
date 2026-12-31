return function checkPacket(I,H) {
 const C=[],need=(id,ok,detail)=>C.push({id,ok:Boolean(ok),detail}),B=Object.fromEntries(I.bodies.map(x=>[x.role,x]));
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const b of I.bodies)need("identity:"+b.role,same(H.pin(b.text),b.pin),"Exact UTF-8/Git/SHA binding.");
 const P=JSON.parse(B.plan.text),O=JSON.parse(B.original_u1_plan.text),K=JSON.parse(B.contracts.text);
 const names=Object.keys(P.providers);
 need("providers124",names.length===124&&same(names,Object.keys(O.providers)),"Same original provider set.");
 for(const n of names){
  need("literal-row:"+n,same(P.providers[n],O.providers[n]),"Complete original record, including authority qualifiers.");
  need("literal-graph:"+n,same(P.graph[n],O.graph[n]),"Complete inherited import list.");
 }
 need("parent-pin",["bytes","sha256","git_blob"].every(k=>P.parent_plan[k]===B.original_u1_plan.pin[k]),"Exact frozen source-plan parent.");
 need("new-targets",P.targets.length===2&&Object.keys(P.pending_providers).length===0&&P.targets.every(t=>t.status==="SOURCE_ONLY_UNCOMPILED"&&t.object===null),"Both new targets remain uncompiled, with no object or acceptance.");
 const modules=new Set(Object.keys(P.graph)),roots=new Set(P.standard_roots),order=new Map(P.topological_order.map((n,i)=>[n,i]));
 need("graph-size",modules.size===126&&P.node_count===126&&order.size===126,"124 inherited plus two new targets.");
 let edges=0,topo=true,resolved=true;
 for(const [n,ds] of Object.entries(P.graph))for(const d of ds){
  if(d.startsWith("P196."))edges++;
  if(modules.has(d)){if(!(order.get(d)<order.get(n)))topo=false;}
  else if(!roots.has(d))resolved=false;
 }
 need("edges",edges===194&&P.project_import_edges===194,"Exact project edges.");
 need("topological",topo&&resolved,"Every source import is resolved in earlier graph nodes or unchanged standard roots.");
 const seen=new Set(),visit=n=>{if(roots.has(n)||seen.has(n))return;seen.add(n);for(const d of P.graph[n]||[])visit(d);};
 visit(P.targets[1].module);
 need("minimal-reachable",seen.size===126&&[...modules].every(n=>seen.has(n)),"Entire selected graph is reached by the physical target.");
 function binders(h){
  let depth=0,start=0,out=[];
  for(let i=0;i<h.length;i++){
   if(h[i]==="("){if(depth===0)start=i+1;depth++;}
   else if(h[i]===")"){depth--;if(depth===0){const s=h.slice(start,i),colon=s.indexOf(":");if(colon<0)throw Error("binder without colon");out.push(...s.slice(0,colon).trim().split(/\s+/));}}
  }
  if(depth!==0)throw Error("unbalanced header");
  return out;
 }
 for(let j=0;j<2;j++){
  const k=K.targets[j],prefix=j===0?"scalar":"physical",s=B[prefix+"_source"].text,a=B[prefix+"_audit"].text,imp=B[prefix+"_imported"].text,t=P.targets[j];
  const start=s.indexOf("theorem "+k.name),end=s.indexOf(" := by",start),header=s.slice(start,end);
  const ai=a.indexOf("example"),ae=a.indexOf(" :=",ai),auditHeader=a.slice(ai,ae);
  need(prefix+":header",header===k.header&&auditHeader===header.replace("theorem "+k.name,"example"),"Literal whole type, no weakened assumptions.");
  need(prefix+":arguments",binders(header).join(" ")===k.args&&binders(header).length===(j===0?39:41),"Every explicit argument supplied in original order.");
  need(prefix+":application",a.includes("_root_."+k.endpoint+"\n    "+k.args),"Fully qualified full-type audit application.");
  need(prefix+":prints",s.includes("#print axioms "+k.name)&&a.includes("#print axioms "+k.endpoint)&&imp===("import "+k.module+"\n#print axioms "+k.endpoint+"\n"),"One source, full-audit and separate imported axiom query.");
  need(prefix+":public-count",(s.match(/^theorem /gm)||[]).length===1&&(a.match(/^example/gm)||[]).length===1,"One public theorem and one full assertion per target.");
  need(prefix+":pins",same(t.source,B[prefix+"_source"].pin)&&same(t.audit,B[prefix+"_audit"].pin)&&same(t.imported_audit,B[prefix+"_imported"].pin),"Selected source and both audits.");
  const imports=s.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7));
  need(prefix+":imports",same(imports,t.imports)&&same(imports,P.graph[k.module]),"Literal complete source imports.");
  need(prefix+":no-hole",!/(^|\s)(sorry|admit|native_decide|by_contra)\b/.test(s)&&!/^\s*(axiom|opaque)\s/m.test(s),"No hole, native_decide, custom axiom, or unsupported by_contra.");
 }
 const p=B.physical_source.text,s=B.scalar_source.text;
 need("same-row-contract",K.targets[1].header.includes("(J : Nat) (x w v u r3 r2 r1 d : Nat → Nat)")&&K.targets[1].header.includes("(room : 8≤J)")&&K.targets[1].header.includes("(ad : Admissible (J+2) d)"),"Same eight rows with explicit final-row admissibility and room8.");
 need("selected-domain",K.targets[1].header.includes("(selected : (4≤d 4 ∧ d 4≤9) ∨ (13≤d 4 ∧ d 4≤18))"),"Selected caller domain remains a public premise.");
 need("neutral-port",K.targets[1].header.includes("(neutral : d 4=9 → carry d (J+2-5)=0)"),"Original neutral-nine caller port remains a public premise.");
 need("prefix8",K.targets[1].header.includes("wordPrefix x 8=[4,9,15,5,11,9,14,8]"),"Exact intended X prefix.");
 need("private-api",B.BTen_source.text.includes("private theorem growing_emission")&&p.includes("let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&p.includes("let name := `Direct196Overflow.BTenEighteenZeroNineReturn.growing_emission"),"Original private supplier identity.");
 for(const n of ["carry_bounded","folded_carry_transition","folded_emission_no_overflow"])need("foundation-api:"+n,B.LychrelDigitSums_source.text.includes("theorem "+n)&&p.includes(n),"Original defining source and actual call.");
 const ng=[["x","J",[5,6,7]],["u","(J+2)",[4,5,6,7]],["r3","(J+2)",[4,5]],["r2","(J+2)",[4,5]],["r1","(J+2)",[4,5]]];
 for(const [q,w,indices] of ng)for(const i of indices)need("NG-cell:"+q+":"+i,p.includes("nongrowing_at "+q+" "+w+" "+i+" "),"Correct same-row width and physical emission index.");
 for(const [q,w] of [["w","J"],["v","(J+1)"]])for(const i of [5,6,7])need("G-cell:"+q+":"+i,p.includes("selectedNineFourteenEightGrowingEmission "+q+" "+w+" "+i+" ")&&p.includes("change nextColumns "+q+" "+w+" "+i+"="),"Complete growing emission at index 5,6,7.");
 need("final-reverse",p.includes("reverse_at d (J+2) 5 ad")&&p.includes("rw [dFar5] at port"),"Neutral caller port is transported using the same final D row.");
 need("scalar-port",s.includes("(neutral : d4=9 → (d5+df6)/10=0)")&&s.includes("have d5large : 16≤d5"),"Scalar reverse-port contradiction is explicit.");
 const delta=JSON.parse(B.physical_delta.text);let f=B.physical_source_original.text,back=p;
 for(const e of delta.edits)f=f.replace(e.old,e.new);
 for(const e of delta.edits)back=back.replace(e.new,e.old);
 need("source-normalization-inverse",delta.edits.length===6&&f===p&&back===B.physical_source_original.text,"Six explicit numeral-type changes; original source preserved.");
 need("references-not-imported",!P.graph[P.targets[1].module].some(x=>x.includes("SelectedCallerThirteen")||x.includes("CallerPorts")),"Historical contract references add no hidden proof dependency.");
 return {status:C.every(x=>x.ok)?"PASS_SOURCE_ONLY_AUTHOR_CHECKS":"FAIL_SOURCE_ONLY_AUTHOR_CHECKS",passed:C.filter(x=>x.ok).length,failed:C.filter(x=>!x.ok).length,checks:C,
   qualification:"Executed JavaScript source, exact contract, graph and custody checks. This is author validation, not an independent peer or Lean/native execution."};
};
