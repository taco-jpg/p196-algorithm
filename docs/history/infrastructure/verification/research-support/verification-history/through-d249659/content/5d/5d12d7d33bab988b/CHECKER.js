return function check(I,H) {
 const checks=[];const need=(name,pass)=>checks.push({name,pass:!!pass});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const key of ["source","full","imported","plan","initial_source","local_provider","argument","prior_art","cell_actual"]){need("whole identity "+key,same(H.pin(I[key].body),I[key].pin));}
 for(const [key,v] of Object.entries(I.references)){need("reference identity "+key,H.pin(v.body).git_blob===(v.pin?.git_blob||v.pin?.blob));}
 const source=I.source.body,full=I.full.body,imported=I.imported.body,plan=JSON.parse(I.plan.body),union=JSON.parse(I.historical_union.body),local=JSON.parse(I.local_provider.body),target=plan.targets[0];
 need("historical union identity",H.pin(I.historical_union.body).git_blob===(I.historical_union.pin.git_blob||I.historical_union.pin.blob));
 need("source safety",!/(^|\n)\s*(?:axiom|opaque)\b|\b(?:sorry|admit|native_decide)\b/.test(source));
 const names=[...source.matchAll(/^theorem\s+([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
 need("three public contracts",same(names,I.contracts.map(x=>x.name))&&names.length===3);
 for(const C of I.contracts){
   need("literal source header "+C.name,source.includes(C.header+" := by\n"));
   need("literal full header "+C.name,full.includes(C.header.replace("theorem "+C.name,"example")+" :=\n  Direct196Overflow.BFiveNineTenFifteenNineGrowing."+C.name+" "+C.arguments));
 }
 const queries=s=>[...s.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
 need("source zero queries",queries(source).length===0);
 need("full three queries",same(queries(full),target.theorem_endpoints)&&queries(full).length===3);
 need("imported three queries",same(queries(imported),target.theorem_endpoints));
 need("no imported proof",!/^\s*(example|theorem|def)\b/m.test(imported));
 const comparisonSource=source.replace(/\bsourcePrefix\b/g,"prefix");
 need("eight exact local binder renames",(source.match(/\bsourcePrefix\b/g)||[]).length===8);
 need("rename inverse",comparisonSource===I.pre_rename_source.body);
 need("rename delta identity",same(H.pin(I.alpha_delta.body),I.alpha_delta.pin));
 need("pre-rename source identity",same(H.pin(I.pre_rename_source.body),I.pre_rename_source.pin));
 need("initial body retained modulo exact rename",comparisonSource.replace(I.append,"")===I.initial_source.body);
 need("append unique",comparisonSource.split(I.append).length===2);
 need("no predicates",!/^\s*(?:def|structure|inductive)\b/m.test(source)&&target.predicate_bodies===0);
 for(const [name,row] of Object.entries(union.providers))need("literal historical provider "+name,same(row,plan.providers[name]));
 need("exact actual F894 row",same(plan.providers[local.module],local)&&local.status==="LOCAL_FOUR_GATE_VERIFIED");
 need("148 providers",Object.keys(plan.providers).length===148&&plan.accepted_provider_count===148);
 need("no pending provider",Object.keys(plan.pending_providers).length===0&&plan.pending_provider_count===0);
 need("one uncompiled target",plan.targets.length===1&&target.object===null&&target.status==="SOURCE_ONLY_UNCOMPILED");
 need("target source identity",same(target.source,I.source.pin));
 need("target full identity",same(target.audit,I.full.pin));
 need("target imported identity",same(target.imported_audit,I.imported.pin));
 need("target endpoint count",target.full_theorem_count===3);
 const rows={...plan.providers,[target.module]:target};
 need("graph149",Object.keys(rows).length===149&&Object.keys(plan.graph).length===149&&plan.node_count===149);
 const pos=Object.fromEntries(plan.topological_order.map((n,i)=>[n,i]));let edges=0;
 for(const [name,row] of Object.entries(rows)){
   need("literal graph imports "+name,same(plan.graph[name],row.imports));
   for(const dep of row.imports){
     if(rows[dep]){edges++;need("dependency order "+name+" -> "+dep,pos[dep]<pos[name]);}
     else need("standard root "+name+" -> "+dep,/^(Lean|Std|Init)(\.|$)/.test(dep));
   }
 }
 need("224 project edges",edges===224&&plan.project_import_edges===224);
 const closure=new Set();function collect(n){if(!rows[n]||closure.has(n))return;closure.add(n);rows[n].imports.forEach(collect);}collect(target.module);
 need("minimal135",closure.size===135&&same(plan.minimal_target_closures[target.module],plan.topological_order.filter(n=>closure.has(n))));
 need("no native or supplier execution",I.native_actions===0&&plan.native_actions===0&&plan.accepted_provider_replays===0&&plan.object_acquisitions===0);
 const required=["actual_seven_two_small_impossible","actual_seven_six_growing_fourth_bounds","growing_actual_plus_nine_balance","growing_actual_equal_balance","zero_nine_growing_terminal_source"];
 for(const n of required)need("reuse existing "+n,source.includes(n)&&!source.includes("theorem "+n));
 need("actual first caller width5",I.contracts[0].header.includes("(room : 5≤n)")&&I.contracts[0].header.includes("(order : b≤c)"));
 need("actual second caller width6",I.contracts[1].header.includes("(room : 6≤n)")&&I.contracts[1].header.includes("[5,9,10,15,9]"));
 need("actual exact sixth caller width7",I.contracts[2].header.includes("(room : 7≤n)")&&I.contracts[2].header.includes("[5,9,10,15,9,9]"));
 for(const C of I.contracts.slice(1)){
   for(const text of ["Canonical (orbit 196 (t-1)) e K","Admissible K (columnSum e K)","nextWidth (columnSum e K) K=n","∀ i,i<n → nextColumns (columnSum e K) K i=columnSum d n i","n≤K+1","carry (columnSum e K) K=1 →"])need("same predecessor "+C.name+" "+text,C.header.includes(text));
 }
 for(let i=1;i<=6;i++){need("ordinary exact-sixth port "+i,I.contracts[2].header.includes("carry (columnSum e K) "+i+"="));need("reflected exact-sixth port "+i,I.contracts[2].header.includes("carry (columnSum e K) (K-"+i+")="));}
 need("free last reflected carry",I.contracts[1].header.includes("z≤r")&&!I.contracts[1].header.includes("z=r"));
 need("exact sixth source and order",I.contracts[2].header.includes("[14,13,6,9+9*c,9*z,9+9*r]")&&I.contracts[2].header.includes("s≤r"));
 const D=JSON.parse(I.cell_actual.body);need("95 local diagnostics",D.rows.length===95&&D.exact_sixth_nine.length===8);for(const [name,pass]of Object.entries(D.checks))need("local scalar "+name,pass);
 return {schema:"p196-5910159-growing-author-actual-v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,native_actions:0,stage_query_counts:[0,0,3,3],qualification:"Actual source/identity/contract/closure checks only. This record is not compilation or a proof of P196."};
};