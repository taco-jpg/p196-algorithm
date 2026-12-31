return function(input){
 const checks=[]; const check=(label,pass)=>checks.push({label,pass:!!pass});
 const s=input.source,full=input.full,imp=input.imported,plan=JSON.parse(input.plan),contracts=JSON.parse(input.contracts),base=JSON.parse(input.basis),row=JSON.parse(input.historyRow),data=JSON.parse(input.data),H=input.pin;
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ns="Direct196Overflow.COneAOneG42NextColumn",mod="P196."+ns,t=plan.targets[0];
 check("one target exact module",plan.targets.length===1&&t.module===mod);
 check("source remains uncompiled",t.status==="SOURCE_ONLY_UNCOMPILED"&&t.object===null);
 for(const [k,v] of [["source",s],["audit",full],["imported_audit",imp]]){
  const p=H(v);check("target pin "+k,["bytes","sha256","git_blob"].every(f=>p[f]===t[k][f]));
 }
 check("literal contracts",same(t.contracts,contracts));
 check("exact imports",same(t.imports,["P196.Direct196Overflow.COneAOneG42PairedHistory","P196.Direct196Overflow.COneOnePairedNine"]));
 check("source imports literal",same([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),t.imports));
 check("native event counts",same(plan.ordered_native_events,[2,0,4,2]));
 check("public declaration counts",t.predicate_bodies===1&&t.full_theorem_count===1&&t.full_literal_declarations===2);
 check("no pending provider",Object.keys(plan.pending_providers).length===0&&plan.pending_provider_count===0);
 check("88 providers",Object.keys(plan.providers).length===88&&plan.provider_count===88);
 check("89 reachable nodes",plan.node_count===89&&plan.reachable_node_count===89);
 check("153 project edges",plan.project_import_edges===153);
 const set=new Set(plan.topological_order);check("unique topo nodes",set.size===89&&plan.topological_order.length===89);
 for(const [m,p] of Object.entries(plan.providers)){
  check("literal original provider "+m,same(p,m===row.module?row:base.providers[m]));
  check("source/object present "+m,typeof p.source?.git_blob==="string"&&typeof p.object?.git_blob==="string"&&p.object.bytes>0);
  check("provider graph exact "+m,same(plan.graph[m],p.imports));
 }
 check("target graph exact",same(plan.graph[mod],t.imports));
 const reach=new Set();function walk(m){if(["Lean","Std"].includes(m)||reach.has(m))return;reach.add(m);for(const n of plan.graph[m]||[])walk(n);}
 walk(mod);check("all nodes reachable",reach.size===89&&[...set].every(x=>reach.has(x)));
 check("topological dependencies",Object.entries(plan.graph).every(([m,deps])=>deps.every(d=>["Lean","Std"].includes(d)||plan.topological_order.indexOf(d)<plan.topological_order.indexOf(m))));
 check("project edge recount",Object.values(plan.graph).flat().filter(x=>!["Lean","Std"].includes(x)).length===153);
 check("accepted history exact",plan.providers[row.module].source.git_blob==="e2d2c53fad7ac81f1690fe213d918a6cb264dd76");
 check("accepted paired exact",plan.providers["P196.Direct196Overflow.COneOnePairedNine"].source.git_blob==="ffb9d481a4a38ec010b4ca9f1a6ea017118062f0");
 check("no G47 pending supplier",!Object.keys(plan.graph).some(x=>x.includes("G47PairedHistory")));
 const di=s.indexOf("def G42NextCases "),da=s.indexOf(" :=\n",di),de=s.indexOf("\n\nset_option maxHeartbeats",da);
 check("definition body literal",s.slice(da+4,de).trim()===contracts[0].body);
 check("definition audit literal",full.includes("("+contracts[0].body+") := Iff.rfl"));
 const ti=s.indexOf("theorem actual_g42_next_cases"),ta=s.indexOf(" := by",ti);
 check("full theorem header literal",s.slice(ti+"theorem actual_g42_next_cases".length,ta).trim()===contracts[1].header&&full.includes("example "+contracts[1].header+" :="));
 check("full application literal",full.includes(contracts[1].name+" "+contracts[1].arguments));
 const sourceA=[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 check("source axiom queries",same(sourceA,["G42NextCases","actual_g42_next_cases"]));
 check("full axiom queries",same([...full.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.query_names));
 check("import checks",same([...imp.matchAll(/^#check (.+)$/gm)].map(x=>x[1]),t.query_names));
 check("import axiom queries",same([...imp.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.query_names));
 check("full declaration counts",(full.match(/^example /gm)||[]).length===2);
 const old=input.oldHistory,oi=old.indexOf("theorem actual_g42_paired_history"),oa=old.indexOf(" :\n",oi),ob=old.indexOf(" := by",oa),oldConclusion=old.slice(oa+3,ob).trimStart();
 check("whole old conclusion literal first",contracts[1].header.includes("("+oldConclusion+") ∧\n    r 8=9"));
 check("derived width/clock rather than caller guards",!contracts[1].header.slice(0,contracts[1].header.indexOf(" :\n")).includes("13≤")&&!contracts[1].header.slice(0,contracts[1].header.indexOf(" :\n")).includes("19≤"));
 check("same supplied actual rows",["(canG : Canonical (orbit 196 t) d n)","(canH : Canonical (orbit 196 (t-1)) h H)","(canJ : Canonical (orbit 196 (t-2)) j J)"].every(x=>contracts[1].header.includes(x)));
 check("full SAME maps retained",["mapH","mapJ","mapG","mapR","mapP"].every(x=>contracts[1].header.includes("("+x+" : ∀")));
 check("same cut7/nine caller",contracts[1].header.includes("(cut : OneZeroCut (n+1) 7 r p) (nine : r 7=9)"));
 check("no independent existential",!contracts[1].header.includes("∃"));
 check("23 explicit joint cases",data.next_case_rows.length===23);
 const names=["j8","g8","j9","h9","g9","r9","jFar9","hFar10","gFar9"];
 const body=data.next_case_rows.map(r=>"  ("+r.map((v,i)=>names[i]+"="+v).join(" ∧ ")+")").join(" ∨\n").trim();
 check("table exactly data rows",body===contracts[0].body);
 check("table low arm8 high arm15",data.next_case_rows.filter(x=>x[0]===1).length===8&&data.next_case_rows.filter(x=>x[0]===5).length===15);
 check("table exact low output set",same([...new Set(data.next_case_rows.filter(x=>x[1]===2).map(x=>x[5]))].sort((a,b)=>a-b),[3,4,9]));
 check("table exact high output set",same([...new Set(data.next_case_rows.filter(x=>x[1]===11).map(x=>x[5]))].sort((a,b)=>a-b),[1,2,3,4,9]));
 check("kernel finite checks present",(s.match(/decide \+kernel/g)||[]).length===3);
 check("finite scalar domains exact",(s.match(/∀ x : Fin 19, ∀ jb hb gb : Fin 2/g)||[]).length===2);
 check("actual bits from original carry bounds",["(J-10) (by omega)","(H-10) (by omega)","(n-10) (by omega)"].every(x=>s.includes(x)));
 check("all six original actual equations supplied",s.includes("reverse9J emitted9J reverse9H emitted9H reverse9G emitted9G small"));
 check("own-width reflection normalization",["J-1-9=J-10","H-1-9=H-10","n-1-9=n-10"].every(x=>s.includes(x)));
 check("growing J/G and flat H emissions",s.includes("oneJ")&&s.includes("growingG")&&s.includes("adH.2.2.2.1 zeroH"));
 check("carry9 G comes from SAME carry8",s.includes("carry (columnSum d n) 9=(columnSum d n 8+carry (columnSum d n) 8)/10 := rfl"));
 check("bound consequence derived from table",s.includes("have bounds := cases_bounds _ _ _ _ _ _ _ _ _ localCases"));
 check("diagnostic models explicitly scalar",s.includes("These finite tuples do not construct")&&s.includes("canonical orbit rows or supply any earlier N ancestry."));
 let models=0;for(const v of data.middle_local_models.results)for(const w of v.witnesses){
  models++;const literal="("+JSON.stringify(v.known)+","+JSON.stringify(w.columns)+","+JSON.stringify(w.nextReflected)+")";
  check("literal scalar diagnostic "+models,s.includes(literal));
 }
 check("32 scalar examples",models===32);
 check("no untrusted escape",!/\b(sorry|admit|axiom|native_decide|by_contra)\b/.test(s));
 check("zero execution and inverse actions",plan.native_actions===0&&plan.provider_replays===0&&plan.new_inverse_values===0&&plan.new_pruning_rounds===0);
 const failed=checks.filter(x=>!x.pass);
 return {status:failed.length?"FAIL":"PASS_SOURCE_COMPARISONS_ONLY",checks:checks.length,failed:failed.length,failures:failed,records:checks,native_status:"NOT_RUN",kernel_status:"NOT_RUN",provider_replays:0,inverse_calls:0};
};