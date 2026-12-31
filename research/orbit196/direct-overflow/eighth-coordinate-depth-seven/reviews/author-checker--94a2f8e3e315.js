function reviewNewRows(F,pin){
 const checks=[],add=(label,ok)=>checks.push({label,pass:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),sig=w=>w.join(","),norm=ws=>JSON.stringify(ws.map(sig).sort());
 const inputs=JSON.parse(F.inputs),d=JSON.parse(F.delta),r=JSON.parse(F.replay),p=JSON.parse(F.plan),cs=JSON.parse(F.contracts).contracts,selected=JSON.parse(F.previousCoverage).added_history.open_frontier.filter(x=>x.depth===7);
 for(const[k,expected]of Object.entries(inputs.files))add("selected pin "+k,eq(pin(F[k]),expected));
 const existing=new Map();for(const text of F.cacheTexts){const x=JSON.parse(text);for(const n of x.nodes??x.added)existing.set(sig(n.word),n);}
 add("literal18353 existing keys",existing.size===18353);
 add("exact270 selected frontier words",selected.length===270&&eq(d.added.map(n=>n.word),selected.map(n=>n.word)));
 add("selected full seven keys unique",new Set(selected.map(x=>sig(x.word))).size===270&&selected.every(x=>x.word.length===7));
 add("no existing source reevaluated",d.added.every(n=>!existing.has(sig(n.word)))&&d.scope.existing_inverse_calls===0);
 add("exact270 independent calls",d.scope.fast_calls===270&&d.scope.slow_calls===270&&d.added.length===270);
 add("old adapter literal kernel",F.adapter.includes(F.kernel)&&F.generator.includes(F.kernel));
 add("skip before fast or slow evaluation",F.generator.indexOf("if(existing.has(k)||done.has(k))")<F.generator.indexOf("const all=fast(word)"));
 add("scope check before evaluation",F.generator.indexOf("item.depth!==7||word.length!==7")<F.generator.indexOf("const all=fast(word)"));
 const keys=new Set(F.keySources.flatMap(s=>[...s.matchAll(/\.node\s+(\d+)\s+0\b/g)].map(m=>Number(m[1]))));
 add("4194 original literal keys",keys.size===4194);
 const head=w=>w.slice(0,3).reduce((a,x)=>19*a+x,1),wc=w=>w.reduce((a,x)=>19*a+x,1);
 let total=0,kept=0,blocked=0;
 for(let idx=0;idx<d.added.length;idx++){
  const n=d.added[idx];total+=n.all.length;kept+=n.edges.length;blocked+=n.blocked.length;
  add("row"+idx+" complete fast/slow multiset",n.fast_slow_agree&&norm(n.all)===norm(n.ordinary_all));
  const yes=[...new Map(n.all.filter(w=>keys.has(head(w))).map(w=>[sig(w),w])).values()],no=n.all.filter(w=>!keys.has(head(w)));
  add("row"+idx+" literal original filter",eq(n.edges,yes)&&eq(n.blocked,no));
  add("row"+idx+" whole width/key/scope",n.word.length===7&&n.all.every(w=>w.length===7)&&n.key===wc(n.word)&&n.authorized_depth===7&&eq(n.initial_eighth_states,selected[idx].states));
  const name=String(idx).padStart(3,"0"),statement=`private theorem row${name} :\n    fastPrefixPredecessors (newRows.getD ${idx} ([],[])).1 =\n      (newRows.getD ${idx} ([],[])).2 := by decide`;
  add("row"+idx+" one ordinary Lean check",F.source.includes(statement));
 }
 add("1150 complete unfiltered predecessors",total===1150);add("858 kept and292 blocked",kept===858&&blocked===292);
 add("50 empty raw and145 empty filtered",d.added.filter(n=>!n.all.length).length===50&&d.added.filter(n=>!n.edges.length).length===145);
 const w=w=>"["+w.join(",")+"]",alls=xs=>"["+xs.map(w).join(",")+"]",body="[\n"+d.added.map(n=>"    ("+w(n.word)+","+alls(n.all)+")").join(",\n")+"\n  ]";
 add("entire public data literal",cs[0].body===body);
 add("source complete data declaration",F.source.includes("def newRows : List (List Nat × List (List Nat)) :=\n  "+body));
 add("full audit entire data body",F.full.includes("newRows = ("+body+") := rfl"));
 for(const c of cs.slice(1))add("full public theorem type "+c.name,F.full.includes("example "+c.header+" := "+c.name+" "+c.arguments));
 add("270 exact private proofs",F.source.match(/^private theorem row/gm)?.length===270);
 add("270 ordered public dispatches",eq(F.source.match(/^  · exact row\d+$/gm),d.added.map((_,i)=>"  · exact row"+String(i).padStart(3,"0"))));
 add("270 rcases membership branches",F.source.includes("  rcases member with "+d.added.map(()=>"rfl").join(" | ")+"\n"));
 add("original ordinary bridge theorem",F.fastSource.includes("theorem fastPrefixPredecessors_mem_iff")&&F.source.includes("rw [←fastPrefixPredecessors_mem_iff,new_rows_fast_exact row member]"));
 add("original compatible bridge theorem",F.inverseSource.includes("theorem mem_prefixPredecessors_iff")&&F.source.includes("rw [←mem_prefixPredecessors_iff,new_rows_ordinary_exact row member]"));
 add("no placeholders or axioms",!/\b(?:sorry|admit|native_decide|unsafe|run_cmd|run_tac)\b/.test(F.source)&&!/^\s*axiom\b/m.test(F.source));
 const names=cs.map(c=>c.name),short=names.map(n=>n.split(".").at(-1));
 add("four source queries",eq(F.source.match(/^#print axioms .*$/gm)?.map(x=>x.split(" ").at(-1)),short));
 add("four full queries",eq(F.full.match(/^#print axioms .*$/gm)?.map(x=>x.split(" ").at(-1)),names));
 add("four imported checks",eq(F.imported.match(/^#check .*$/gm)?.map(x=>x.split(" ").at(-1)),names));
 add("four imported prints",eq(F.imported.match(/^#print axioms .*$/gm)?.map(x=>x.split(" ").at(-1)),names));
 add("native audit counts4/0/8/4",eq(p.targets[0].source_stage_query_contract,[4,0,8,4]));
 const basis=JSON.parse(F.basis);for(const name of Object.keys(p.providers))add("literal original provider "+name,eq(p.providers[name],basis.providers[name]));
 add("two originals zero pending",Object.keys(p.providers).length===2&&Object.keys(p.pending_providers).length===0);
 add("three nodes/two edges",p.node_count===3&&p.reachable_node_count===3&&p.project_import_edges===2);
 add("exact selected source/full/imported",eq(p.targets[0].source,pin(F.source))&&eq(p.targets[0].audit,pin(F.full))&&eq(p.targets[0].imported_audit,pin(F.imported)));
 add("source-only no object",p.targets[0].status==="SOURCE_ONLY_UNCOMPILED"&&p.targets[0].object===null);
 add("exact augmented node count",d.node_count===18623&&d.parent_node_count===18353);
 add("SAME root states only",eq(r.initial,[{x:0,h:0},{x:1,h:0},{x:2,h:0},{x:3,h:0},{x:4,h:0},{x:9,h:0}]));
 add("depth7 now fully cached",r.layers[7].words===317&&r.layers[7].cached===317&&r.layers[7].missing_words===0);
 add("OPEN frontier856 preserved",r.open_frontier.length===856&&d.frontier.length===856&&eq(r.open_frontier,d.frontier));
 add("OPEN split591/202/63",eq([8,9,10].map(depth=>r.open_frontier.filter(x=>x.depth===depth).length),[591,202,63]));
 const cap=w=>[2,14,14,17,4].every((v,i)=>w[i]===v)&&w[5]<=4;
 add("new native646 cap zero matches",d.added.every(n=>!cap(n.word))&&[...existing.values()].every(n=>!cap(n.word))&&r.open_frontier.every(n=>!cap(n.word)));
 const failures=checks.filter(x=>!x.pass);return{schema:"P196_C1A1_DEPTH7_ROWS_AUTHOR_RESULT_V1",status:failures.length?"FAIL":"PASS_SOURCE_DATA_REVIEW_NOT_LEAN_RUN",checked:checks.length,failed:failures.length,failures,checks,new_fast_evaluations:270,new_slow_evaluations:270,existing_inverse_evaluations:0,author_review_inverse_reruns:0,native_actions:0};
}
