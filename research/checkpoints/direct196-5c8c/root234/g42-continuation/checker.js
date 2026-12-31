function review(I,H){
 const checks=[],ck=(name,p)=>checks.push({name,pass:!!p}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const p=I.plan,t=p.targets[0],c=t.contracts[0],s=I.source;
 for(const[k,v]of Object.entries(I.files))ck("whole identity "+k,same(H.pin(v.body),v.pin));
 ck("exact public type",s.includes("theorem actual_g42_paired_history\n    "+c.header+" := by"));
 ck("whole typed full application",I.full.includes("example "+c.header+" :=\n  "+c.name+" "+c.arguments));
 ck("one public and two private lemmas",(s.match(/^theorem /gm)||[]).length===1&&(s.match(/^private theorem /gm)||[]).length===2);
 ck("all caller SAME rows",c.arguments==="t n H J d h j canG canH canJ headG nextH nextJ mapH mapJ g7 g8");
 ck("three actual canonical callers",(c.header.match(/Canonical \(orbit 196/g)||[]).length===3);
 ck("caller no added width clock",!c.header.slice(0,c.header.indexOf(" :\n")).includes("room :")&&!c.header.slice(0,c.header.indexOf(" :\n")).includes("clock :"));
 ck("caller same exact maps",c.header.includes("nextColumns (columnSum h H) H k=columnSum d n k")&&c.header.includes("nextColumns (columnSum j J) J k=columnSum h H k"));
 ck("no ancestor factory",!s.includes("previous_columns")&&!s.includes("previous_filtered")&&!c.header.includes("∃"));
 const literal=[
 ["actual numeric width","DecimalWidthGrowth.numeric196_width_bounds t"],
 ["same canonical width","canonical_unique canG canU"],
 ["reuse exact G42 room","reuseG42History[room_of_head] false n (columnSum d n) three adG headG"],
 ["derived clock19","have clock : 19≤t := by omega"],
 ["same raw H map","rw [projectedH,headG] at rawH"],
 ["literal unique H","change wordPrefix (columnSum h H) 7=[5,7,10,17,13,7,11] at headH"],
 ["H flat uses first5","outer_small_no_overflow (columnSum h H) H adH"],
 ["H exact width","have exactH : H=n"],
 ["same raw J map","rw [projectedJ,headH] at rawJ"],
 ["actual J clock2 supplier","(t-2) J j canJ (by omega)"],
 ["whole original filter","reuseG42History[filteredPredecessors] [5,7,10,17,13,7,11]"],
 ["original take3 connection","reuseG42HistoryOriginal[take_prefix] (columnSum j J) 7 3"],
 ["precise G42 half of original certificate","reuseG42History[grandparent_ports_checked]).1"],
 ["exact J6 alternatives","have j6Cases : columnSum j J 6=8 ∨ columnSum j J 6=17"],
 ["J actual growth","OverflowNormalizationNine.outer_large_overflow"],
 ["exact J own width","have exactJ : J+1=H"],
 ["ordinary H6","have low6H : carry (columnSum h H) 6=0"],
 ["H reflected7 from own emission6","show H-1-6=H-7 by omega"],
 ["H reverse7 own width","show H-1-7=H-8 by omega"],
 ["G7 maps to H7 equation","rw [mapH 7 (by omega),g7,low7H"],
 ["H7 exact solver","obtain ⟨h7,far8H⟩ := flat_sixteen"],
 ["J growing7 physical map","rw [mapJ 7 (by omega),h7"],
 ["J6=8 contradicted","rcases j6Cases with eight | seventeen"],
 ["J low7 uses carry6","change (columnSum j J 6+carry (columnSum j J) 6)/10=1"],
 ["J7 and reflected7 simultaneous","have hereJ : columnSum j J 7=9 ∧ carry (columnSum j J) (J-7)=0"],
 ["J reverse7 same reflected8","rw [far7J,j7,show J-1-7=J-8 by omega]"],
 ["H next reverse retained","rw [far8H,show H-1-8=H-9 by omega]"],
 ["G8 physical H flat map","rw [mapH 8 (by omega),low8H"],
 ["J reverse8 not dropped","rw [far8J,show J-1-8=J-9 by omega]"],
 ["J8 output same H","rw [mapJ 8 (by omega),show (8:Nat)-1=7 by decide,j7,low8J,far8J]"],
 ["all ports returned","low7H,far7H,low8H,far8H,low7J,far7J,low8J,far8J,triples,low9J,low9H"]];
 for(const[n,x]of literal)ck(n,s.includes(x));
 ck("no new finite or orbit evaluation",!s.includes("decide +kernel")&&!s.includes("#eval")&&!s.includes("native_decide"));
 ck("no proof escape",!(/\b(sorry|admit|axiom)\b/).test(s));
 let scalarCases=0;
 for(let a=0;a<=18;a++)for(let b=0;b<=1;b++){
  const reverse=Math.floor((a+b)/10),emitted=(a+1)%10+(a+b)%10,z=a%10+(a+b)%10;
  ck("flat16 scalar "+a+","+b,!(reverse===0&&emitted===16)||(a===7&&b===1));
  ck("flat next pair scalar "+a+","+b,!(reverse===1&&(z===2||z===11))||((a===11&&b===0&&z===2)||(a===15&&b===1&&z===11)));
  scalarCases++;
 }
 for(const[n,r]of Object.entries(I.parent.providers))ck("literal original qualified "+n,same(p.providers[n],r));
 const old=I.parent.targets[0],q=p.pending_providers[old.module];
 ck("sole pending exact parent",Object.keys(p.pending_providers).length===1&&q.source.git_blob===old.source.git_blob&&same(q.imports,old.imports)&&same(q.audit,old.audit)&&same(q.imported_audit,old.imported_audit));
 ck("complete pending original contracts",same(q.contracts,old.contracts)&&q.status==="SOURCE_ONLY_UNCOMPILED"&&q.object===null);
 const seen=new Set(p.standard_roots);let edges=0,ordered=true;
 for(const n of p.topological_order){if(!p.graph[n].every(x=>seen.has(x)))ordered=false;seen.add(n);edges+=p.graph[n].filter(x=>x.startsWith("P196.")).length;}
 const reach=new Set();function walk(n){if(!p.graph[n]||reach.has(n))return;reach.add(n);p.graph[n].forEach(walk);}walk(t.module);
 ck("87reachable150edges",ordered&&p.provider_count===85&&p.pending_provider_count===1&&p.node_count===87&&reach.size===87&&edges===150&&p.project_import_edges===150);
 ck("literal target imports",same([...s.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),t.imports));
 ck("audit counts",t.full_theorem_count===1&&t.predicate_bodies===0&&t.full_literal_declarations===1);
 ck("1/0/2/1 events",(s.match(/^#print axioms /gm)||[]).length===1&&(I.full.match(/^#print axioms /gm)||[]).length===1&&(I.imported.match(/^#(?:check|print axioms) /gm)||[]).length===2&&same(p.ordered_native_events,[1,0,2,1]));
 ck("no accepted target claim",t.object===null&&p.status==="SOURCE_ONLY_UNCOMPILED");
 return{schema:"P196_G42_PAIRED_HISTORY_AUTHOR_RESULT_V1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FINDING",checks:checks.length,failed:checks.filter(x=>!x.pass),comparisons:checks,scalar_cases:scalarCases,native_calls:0,inverse_calls:0,pruning_calls:0,provider_replays:0};
}