const F=ctx.files,raw=F["HOSTED_RUNNER.py"],G=JSON.parse(F["SOURCE_IMPORT_CLOSURE.json"]),std=JSON.parse(F["STANDARD_LIBRARY_PINS.json"]),selected=JSON.parse(raw.split("\n").find(x=>x.startsWith("SELECTED_PROVIDERS = ")).slice(21));const rows=[];
const add=(id,pass,evidence)=>rows.push({id,pass,evidence});
const stdRow=std.files.find(x=>x.path==="lib/lean/Std.olean");
add("runtime_Std_is_existing1471_pinned_leaf",std.files.length===1471&&stdRow?.bytes===17800&&stdRow?.sha256==="7d3771da25b893da62564bf8198487ff28f01af5cbd410be88d493a4921b2bb1",{row:stdRow,project_provider:false});
const reach=new Set(),missing=[];function walk(n){if(n==="Std")return;if(reach.has(n))return;if(!Object.hasOwn(G.accepted_imports,n)){missing.push(n);return;}reach.add(n);for(const d of G.accepted_imports[n])walk(d);}G.direct_imports.forEach(walk);
add("minimal_provider_transitive_closure",missing.length===0&&JSON.stringify([...reach].sort())===JSON.stringify([...selected].sort()),{reachable:reach.size,missing,excluded_runtime_leaf:"Std"});
const n="P196.Foundations.LychrelDigitSums";add("topological_edges:"+n,G.accepted_imports[n].every(d=>d==="Std"||(selected.indexOf(d)>=0&&selected.indexOf(d)<selected.indexOf(n))),{imports:G.accepted_imports[n],runtime_binding:stdRow});
return rows;