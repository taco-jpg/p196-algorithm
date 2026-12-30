function reviewSixJoinsAndImports(cache,z,shared,graph,span,H){
 const checks=[];const norm=s=>s.replace(/\s+/g,""),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function check(id,pass){checks.push({id,pass:!!pass});if(!pass)throw Error(id);}
 function decl(path,name){const d=span(cache[path].text).find(x=>x.name===name);if(!d)throw Error(path+name);return d.complete;}
 const configs=[["short","Terminal21TwelfthSixShort","s","shortGuard",z.first_cover.stages,"To36"],["long","Terminal21TwelfthSixLong","l","lateGuard",z.second_cover.stages,"To53"],["third","Terminal21TwelfthSixThird","t","lateGuard",z.third_cover.stages.filter(x=>x.phase<=36),"To36"],["shared","Terminal36TwelfthOneTwoSix","shared","lateGuard",shared.stages,"To53"]];
 for(const [key,base,pre,guard,stages,to]of configs){
  const path=base+to+"Support.lean.txt",s=cache[path].text;
  const expectedImports=stages.slice(0,-1).map(x=>"P196.W20ScalarT240."+base+"Step"+x.phase);
  check("aggregate-imports-"+key,eq([...s.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),expectedImports));
  for(const st of stages.slice(0,-1)){const n=st.phase,name=key+"Step"+n;
   const expected="theorem "+name+" : treeStepClaim "+n+" "+pre+"At"+n+" "+pre+"Tree"+(n+1)+" ("+guard+" "+(n+1)+") :=\n  "+base+"Step"+n+"."+name+"\n";
   check("aggregate-proof-"+name,norm(decl(path,name))===norm(expected));
   check("aggregate-print-"+name,s.includes("#print axioms "+name));
  }
 }
 const path="Terminal36TwelfthOneTwoSixBranches.lean.txt",b=cache[path].text;
 let pieceCount=0;
 for(const [digit,label]of[[1,"One"],[2,"Two"],[6,"Six"]]){
  const name="branch"+label,ps=[...b.matchAll(new RegExp("^private def ("+name+"Part\\d+) : List \\(List Nat\\) := ([^\\n]+)$","gm"))].map(m=>({name:m[1],rows:JSON.parse(m[2])}));
  const list=JSON.parse(b.match(new RegExp("^def "+name+"36 : List \\(List Nat\\) := ([^\\n]+)$","m"))[1]);
  check("branch-partition-"+label,eq(ps.flatMap(p=>p.rows),list));
  check("branch-partition-lengths-"+label,ps.every((p,i)=>p.rows.length>0&&p.rows.length<=8&&(i===ps.length-1||p.rows.length===8)));
  for(const p of ps){const expected="private theorem "+p.name+"_contains :\n    "+p.name+".all (fun q => contains q sharedTree36)=true := by\n  decide +kernel\n";check("branch-kernel-"+p.name,norm(decl(path,p.name+"_contains"))===norm(expected));pieceCount++;}
  const partition=ps.slice(0,-1).reduceRight((t,p)=>p.name+" ++ ("+t+")",ps.at(-1).name);
  const pair=ps.slice(0,-1).reduceRight((t,p)=>"⟨"+p.name+"_contains, "+t+"⟩",ps.at(-1).name+"_contains");
  const expected="theorem "+name+"IntoShared (q : List Nat) (hq : q∈"+name+"36) : q∈sharedAt36 := by\n  have all : "+name+"36.all (fun q => contains q sharedTree36)=true := by\n    have partition : "+name+"36 = "+partition+" := by rfl\n    rw [partition]\n    simp only [List.all_append, Bool.and_eq_true]\n    exact "+pair+"\n  exact contains_mem q sharedTree36 (List.all_eq_true.mp all q hq)\n";
  check("branch-complete-inclusion-"+label,norm(decl(path,name+"IntoShared"))===norm(expected));
 }
 const seed=cache["Terminal21TwelfthSixSeedSupport.lean.txt"].text;
 const good=JSON.parse(seed.match(/^def goodLong : List \(List Nat\) := ([^\n]+)$/m)[1]);
 check("seed-good-long",eq(good,z.good_long));
 check("seed-short-complement",eq(z.first_cover.stages[0].states,z.short_choices.filter(x=>!z.good_short.includes(x)).map(x=>z.core21.concat(x))));
 const goodSet=new Set(good.map(JSON.stringify));check("seed-long-complement",eq(z.second_cover.stages[0].states,z.long_seeds.filter(x=>!goodSet.has(JSON.stringify(x)))));
 check("seed-third-extension",eq(z.third_cover.stages[0].states,good.flatMap(q=>Array.from({length:19},(_,r)=>q.concat(r)))));
 check("third-shared-equality-proof",norm(decl("Terminal21TwelfthSixThirdToShared.lean.txt","third36_eq_branchSix"))===norm("theorem third36_eq_branchSix : tAt36=branchSix36 := by rfl"));
 check("shared-final-equality-proof",norm(decl("Terminal36TwelfthOneTwoSixFinalCover.lean.txt","final_cover_eq"))===norm("theorem final_cover_eq : sharedAt53=Terminal20TwelfthOneTwoSixBoundary.at53 := by rfl"));
 const selected=Object.keys(cache).filter(p=>!p.startsWith("api/")).map(p=>"P196.W20ScalarT240."+p.replace(/\.lean\.txt$/,""));
 check("selected-module-identity",eq([...selected].sort(),[...graph.selected_modules].sort()));
 for(const [path,src]of Object.entries(cache)){
  const name=path==="api/ExceptionalHead.lean.txt"?"P196.W20ScalarT240.OuterHead":"P196.W20ScalarT240."+path.replace(/^api\//,"").replace(/\.lean\.txt$/,"");
  const imports=[...src.text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
  check("source-imports-"+path,eq(imports,graph.graph[name]));
  if(!path.startsWith("api/"))check("no-unjustified-proof-commands-"+path,!/\b(sorry|admit|unsafe|native_decide|axiom)\b/.test(src.text));
 }
 const done=new Set(),active=new Set(),external=new Set(graph.external);
 function visit(m){if(external.has(m)||done.has(m))return;if(active.has(m))throw Error("cycle "+m);if(!graph.graph[m])throw Error("missing "+m);active.add(m);graph.graph[m].forEach(visit);active.delete(m);done.add(m);}
 selected.forEach(visit);
 check("graph-total",Object.keys(graph.graph).length===408);
 check("graph-selected",selected.length===176);
 check("no-unresolved",graph.unresolved.length===0);
 const order=new Map(graph.selected_build_order.map((m,i)=>[m,i]));
 for(const m of selected)for(const dep of graph.graph[m])if(order.has(dep))check("selected-topology-"+m+"-"+dep,order.get(dep)<order.get(m));
 return{schema:"p196-root-six-joins-imports-review-v1",status:"PASS_SOURCE_ONLY",checks,counts:{checks:checks.length,branch_pieces:pieceCount,selected_modules:176,graph_modules:408,reachable_modules:done.size,actual_import_source_files:Object.keys(cache).length},Lean_invocations:0,transition_evaluations:0};
}