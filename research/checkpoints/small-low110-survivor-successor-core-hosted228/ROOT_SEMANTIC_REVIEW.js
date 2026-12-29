function reviewSemantics228(f,H,parse){
 const rows=[],ok=(name,pass)=>rows.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),J=p=>JSON.parse(f[p]);
 const input=J("INPUT_BINDINGS.json"),identity=J("ACCEPTED_OBJECT_IDENTITIES_51.json"),manifest=J("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),graph=J("SOURCE_IMPORT_CLOSURE.json"),runner=f["HOSTED_RUNNER.py"];
 const target=parse(runner.match(/\nTARGETS = ([\s\S]*?)\nSTANDARD_PINS =/)[1].trim());
 const selected=parse(runner.match(/SELECTED_PROVIDERS = ([\s\S]*?)\nTARGETS =/)[1].trim());
 const pinMatch=(x,y)=>["bytes","sha256","git_blob_sha1"].every(k=>x[k]===y[k]);
 for(const [key,path]of Object.entries(input.pin_paths))ok("input exact pin "+key,pinMatch(H.fingerprint(f[path]),input.pins[key]));
 const oldIds=J("reference/baseline223/ACCEPTED_OBJECT_IDENTITIES_50.json"),oldM=J("reference/baseline223/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),oldG=J("reference/baseline223/SOURCE_IMPORT_CLOSURE.json");
 ok("51 identities with original50 unchanged",identity.objects.length===51&&same(identity.objects.slice(0,50),oldIds.objects));
 ok("35 carriers with original34 unchanged",manifest.objects.length===35&&same(manifest.objects.slice(0,34),oldM.objects));
 ok("sole new221 historical row",identity.objects.at(-1).module==="OneEightLow111FifteenSixReduction");
 ok("sole new221 carrier row",manifest.objects.at(-1).module==="OneEightLow111FifteenSixReduction");
 ok("no false fresh local presence",identity.objects.at(-1).exists===null&&identity.objects.at(-1).resolved_path===null);
 ok("selected graph runner and manifest order",same(selected,graph.topological_order)&&same(selected,manifest.objects.map(x=>x.module))&&selected.length===35&&new Set(selected).size===35);
 for(const [module,imports]of Object.entries(oldG.accepted_imports))ok("preserved import graph "+module,same(graph.accepted_imports[module],imports));
 const seen=new Set(),active=new Set();let cycle=false,missing=false;
 function visit(m){if(m==="Std"||seen.has(m))return;if(active.has(m)){cycle=true;return;}if(!graph.accepted_imports[m]){missing=true;return;}active.add(m);for(const p of graph.accepted_imports[m])visit(p);active.delete(m);seen.add(m);}
 graph.direct_imports.forEach(visit);
 ok("35 exact reachable providers no cycle or unresolved import",!cycle&&!missing&&same([...seen].sort(),[...selected].sort()));
 for(const module of selected)ok("topological parents before "+module,graph.accepted_imports[module].every(p=>p==="Std"||selected.indexOf(p)>=0&&selected.indexOf(p)<selected.indexOf(module)));
 ok("35 graph and closure counts",graph.selected_total===35&&Object.keys(graph.accepted_imports).length===35&&same(manifest.accepted_imports,graph.accepted_imports));
 ok("62 encoded parts",manifest.objects.reduce((n,r)=>n+r.parts.length,0)===62&&graph.encoded_parts===62);
 ok("78043736 original object bytes",manifest.objects.reduce((n,r)=>n+r.expected_object.bytes,0)===78043736&&graph.total_object_bytes===78043736);
 return {rows,target,selected,pinMatch};
}