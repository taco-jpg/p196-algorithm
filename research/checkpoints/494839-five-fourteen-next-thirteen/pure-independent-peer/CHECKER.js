function r14PurePeerChecks(I,H){
 const C=[],add=(id,pass,detail)=>{const x={id,pass:!!pass};if(detail!==undefined)x.detail=detail;C.push(x)},eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),pin=x=>({git_blob:x?.git_blob,bytes:x?.bytes,sha256:x?.sha256});
 const S=I.source, D=I.contracts, Old=I.oldContracts, Inv=I.inverse, P=I.parent;
 const imports=s=>[...s.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 add("source.identity",eq(H(S),pin(I.sourcePin)));add("source.bytes6733",H(S).bytes===6733);
 add("source.imports",eq(imports(S),D.imports));add("source.options",eq(S.match(/^set_option .+$/gm),D.options));
 add("source.namespace",S.includes("namespace "+D.namespace+"\n")&&S.trimEnd().endsWith("end "+D.namespace));
 add("source.no_holes",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(S.replace(/^#print axioms.*$/gm,"")));
 add("source.audits10",D.audits.length===10&&eq(S.match(/^#print axioms .+$/gm),D.audits.map(a=>a.command)));
 add("source.declarations28",D.declarations.length===28);
 for(const d of D.declarations){
 const id=d.name;add("decl.pin."+id,eq(pin(d.source),pin(I.sourcePin)));
 add("decl.hash."+id,eq(H(d.full_declaration),pin(d.declaration_identity)));
 add("decl.slice."+id,S.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
 add("decl.type_prefix."+id,!!d.full_type&&d.full_declaration.startsWith(d.full_type));
 add("decl.public."+id,d.visibility==="public"&&!d.full_declaration.startsWith("private "));
 add("decl.qualified."+id,d.qualified_name===D.namespace+"."+d.name);
 add("decl.named."+id,new RegExp("^"+d.kind+"\\s+"+d.name+"(?:\\s|$)").test(d.full_declaration));
 if(d.kind==="theorem")add("decl.complete_type."+id,d.full_type===d.full_declaration.slice(0,d.full_declaration.indexOf(":= by")).trimEnd());
 }
 const names=new Set(D.declarations.map(d=>d.name));add("decl.unique",names.size===28);
 for(const [i,a] of D.audits.entries()){add("audit.target."+i,names.has(a.name));add("audit.name."+i,a.qualified_name===D.namespace+"."+a.name);}
 add("metadata.inverse_source",eq(pin(Inv.source),pin(I.sourcePin)));
 add("metadata.before_raw",Inv.before_raw===I.oldContractsRaw);add("metadata.after_raw",Inv.after_raw===I.contractsRaw);
 add("metadata.before_hash",eq(H(Inv.before_raw),pin(Inv.before)));add("metadata.after_hash",eq(H(Inv.after_raw),pin(Inv.after)));
 const old=JSON.parse(I.oldContractsRaw);add("metadata.path",Inv.path==="/declarations/27/full_type");
 add("metadata.old_type",old.declarations[27].full_type===Inv.before_type);add("metadata.new_type",D.declarations[27].full_type===Inv.after_type);
 old.declarations[27].full_type=Inv.after_type;add("metadata.only_one_field",eq(old,D));
 old.declarations[27].full_type=Inv.before_type;add("metadata.inverse",eq(old,Old));
 add("metadata.body_unchanged",D.declarations.every((d,i)=>d.full_declaration===Old.declarations[i].full_declaration));
 const N=new Map(P.current_boundary.nodes.map(n=>[n.module,n])), R=new Map(I.registry.map(r=>[r.module,r])), Sel=new Map(I.selection.subjects.map(s=>[s.module,s])), W=new Map(I.providers.map(s=>[s.module,s]));
 const reached=new Set(),missing=[],edges=[];function walk(m){if(!m.startsWith("P196.")||reached.has(m))return;reached.add(m);const n=N.get(m);if(!n){missing.push(m);return}for(const x of n.imports){edges.push({from:m,to:x});walk(x)}}D.imports.forEach(walk);
 add("cone.complete",missing.length===0);add("cone.size16",reached.size===16);
 const cats={accepted1053:0,selected61:0,parent_outside61:0};const consumed=new Set(I.ledger.consumed_source_ids);
 for(const m of reached){
  const n=N.get(m),r=R.get(m),s=Sel.get(m),w=W.get(m);add("cone.node."+m,!!n);
  if(r){cats.accepted1053++;add("accepted.source."+m,eq(pin(r.source),pin(n.source)));add("accepted.imports."+m,eq(r.imports,n.imports));}
  else if(s){cats.selected61++;add("selected.source."+m,eq(pin(s.source),pin(n.source)));add("selected.imports."+m,eq(s.imports,n.imports));add("selected.baseline_unconsumed."+m,!consumed.has(n.source.git_blob));}
  else{cats.parent_outside61++;add("outside.exact_parent."+m,m==="P196.W20ScalarT240.Terminal69FiveSeventhColumnRefinedAlgebra"&&eq(pin(n.source),pin(I.parentPurePin)));add("outside.baseline_unconsumed."+m,!consumed.has(n.source.git_blob));}
  if(w){add("provider.hash."+m,eq(H(w.full_source),pin(w.source)));add("provider.current_graph."+m,eq(pin(w.source),pin(n.source)));add("provider.imports."+m,eq(imports(w.full_source),n.imports));}
  else add("provider.metadata_only_accepted."+m,!!r&&["P196.W20ScalarT240.HeadDomains","P196.W20ScalarT240.OuterHead"].includes(m));
 }
 add("cone.current_counts",eq(cats,{accepted1053:9,selected61:6,parent_outside61:1}));
 for(const e of edges)add("cone.edge."+e.from+"."+e.to,e.to.startsWith("P196.")?N.has(e.to):["Std","Lean"].includes(e.to));
 const targets=[
 ["seventh74","Terminal69FiveSeventhColumnRefined","seventh74","P196.W20ScalarT240.Terminal69FiveSeventhColumnRefinedAlgebra"],
 ["seventh75","Terminal69FiveSeventhColumnRefined","seventh75","P196.W20ScalarT240.Terminal69FiveSeventhColumnRefinedAlgebra"],
 ["fifth77","Terminal76OneSixthNextFifth","fifth77","P196.W20ScalarT240.Terminal76OneSixthNextFifthAlgebra"],
 ["fifth78","Terminal76OneSixthNextFifth","fifth78","P196.W20ScalarT240.Terminal76OneSixthNextFifthAlgebra"],
 ["fifth79","Terminal76OneSixthNextFifth","fifth79","P196.W20ScalarT240.Terminal76OneSixthNextFifthAlgebra"],
 ["nextFifth","Terminal76OneSixthNextFifth","nextFifth","P196.W20ScalarT240.Terminal76OneSixthNextFifthAlgebra"],
 ["fourth1","Terminal0SixOneFifth","fourth1","P196.W20ScalarT240.Terminal0SixOneFifthAlgebra"],
 ["fourth2","Terminal0SixOneFifth","fourth2","P196.W20ScalarT240.Terminal0SixOneFifthAlgebra"]];
 for(const[a,ns,n,m]of targets){add("alias.body."+a,S.includes("abbrev "+a+" := "+ns+"."+n+"\n"));add("alias.provider."+a,reached.has(m)&&W.get(m).full_source.includes("def "+n+" "));}
 const traceRows=[
 ["t73","8+c"],["a73","(t73+e)/10"],["u74","1+a73"],["v75","3+a73"],
 ["p74","seventh74 t73 e"],["z75","seventh75 u74 p74 f"],["c75","(z75+g)/10"],["n76","8+a73"],
 ["x76","seventh76 z75 g"],["a76","(x76+h)/10"],["r77","fifth77 n76 a76"],["x77","sixth77 n76 x76 h"],
 ["b77","(x77+i)/10"],["r78","fifth78 r77 b77"],["x78","sixth78 r77 x77 i"],["c78","(x78+j)/10"],
 ["r79","fifth79 r78 c78"],["x79","sixth79 r78 x78 j"],["d79","(x79+k)/10"],["z0","nextFifth r79 d79"],
 ["x0","nextSixth r79 x79 k"],["a0","(x0+l)/10"],["y1","fourth1 z0 a0"],["x1","nextFirstFifth z0 x0 l"],
 ["a1","(x1+m)/10"],["p2","fourth2 y1 a1"]];
 for(const[n,e]of traceRows)add("trace.let."+n,S.includes("  let "+n+" := "+e+"\n"));
 const selected=D.declarations.find(d=>d.name==="selected_of_equations").full_declaration;
 const order=["t","a","u","v","p","z","V","n","x76","A","r","x77","B","s","x78","C","t79","x79","D","z0","x0","E","y","x1","F","p2"];
 add("equations.subst_order",eq([...selected.matchAll(/^  subst (\w+)$/gm)].map(m=>m[1]),order));
 add("equations.same_certificate_call",selected.includes("exact fourteen_certificate c e f g h i j k l m ⟨incoming,flow,source⟩"));
 const cert=D.declarations.find(d=>d.name==="fourteen_certificate").full_declaration;
 add("certificate.ten_independent_bits",cert.includes("∀ (c e f g h i j k l m : Fin 2)"));
 add("certificate.same_trace_twice",(cert.match(/trace c\.val e\.val f\.val g\.val h\.val i\.val j\.val k\.val l\.val m\.val/g)||[]).length===2);
 add("certificate.three_ports_unfolded",cert.includes("unfold Gate Selected Terminal73TenSixthIncoming.IncomingPort\n    Terminal76OneSixthNextFifth.Flow Terminal0SixOneFifth.SourcePort"));
 add("certificate.kernel_spelling",cert.includes("  decide +kernel"));
 const failures=C.filter(x=>!x.pass);return {schema:"P196_R14_PURE_INDEPENDENT_STATIC_CHECKS_V1",checks:C,count:C.length,failures,failure_count:failures.length,dependency_counts:cats,qualification:"Static source/metadata/import/inverse checks only. No source, Lean, finite certificate or diagnostic script evaluation."};
}
