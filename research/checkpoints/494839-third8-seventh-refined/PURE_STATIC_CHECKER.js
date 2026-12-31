function checkSeventhPure(api,work,seams,evidence,registry,H){
 const c=[],add=(id,ok)=>c.push({id,ok:!!ok}),eq=(id,a,b)=>add(id,H.equal(a,b));
 const pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}),raw=api.whole_sources[0].full_source;
 const by=new Map(api.own_declarations.filter(d=>d.kind!=="instance").map(d=>[d.name,d])),sources=new Map(api.whole_sources.map(s=>[s.module,s]));
 eq("root-whole",raw,work.source_text);eq("root-pin",H.textPin(raw),pin(work.source));
 for(const s of api.whole_sources){eq("whole:"+s.module,H.textPin(s.full_source),pin(s.source));eq("imports:"+s.module,[...s.full_source.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]),s.imports);if(s.module!==api.subject.module){const r=registry.find(x=>x.module===s.module);add("accepted:"+s.module,!!r);if(r)eq("accepted-pin:"+s.module,pin(r.source),pin(s.source));}}
 for(const d of [...api.own_declarations,...api.retained_defining_contracts]){const s=sources.get(d.module),id=d.module+"|"+d.name;add("definition-whole:"+id,!!s);if(s){eq("definition-pin:"+id,pin(d.source),pin(s.source));eq("definition-span:"+id,s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length),d.full_declaration);eq("definition-content:"+id,H.textPin(d.full_declaration),pin(d.declaration_identity));add("definition-type:"+id,d.full_declaration.startsWith(d.full_type));}}
 const names=["phase5_certificate","phase9_certificate","phase13_certificate","phase17_certificate","phase9_from_seam","phase13_from_seam","phase17_from_seam","indexed_refined_values","six_one_refined_values","six_six_refined_values","seven_one_refined_values","seven_five_refined_values"];
 eq("ordered-audits",api.subject.audits.map(a=>a.name),names);eq("raw-audits",[...raw.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),names);
 for(const a of api.subject.audits){add("public-audit:"+a.name,by.get(a.name)?.visibility==="public");eq("exact-label:"+a.name,a.expected_output_name,api.namespace+"."+a.name);}
 eq("counts",api.counts,{own_named_declarations:42,own_anonymous_instances:4,own_total_declarations:46,retained_declarations:92,whole_sources:7,audits:12});
 add("no-admit",!/^(\s*)(sorry|admit|axiom|unsafe|opaque)\b/m.test(raw));add("no-native-decide",!raw.includes("native_decide"));eq("four-certificate-bodies",(raw.match(/decide \+kernel/g)||[]).length,4);
 const lists=d=>[...d.full_declaration.matchAll(/\[[0-9,\s]+\]/g)].map(m=>JSON.parse(m[0])),a=lists(by.get("allowed")),prev=lists(by.get("previousAllowed"));
 eq("allowed-literals",a,work.allowed);eq("previous-literals",prev,work.previous_allowed);eq("allowed-lengths",a.map(x=>x.length),[9,7,6,7]);eq("remaining-total",a.flat().length,29);eq("previous-total",prev.flat().length,48);
 eq("recorded-allowed",seams.allowed,a);eq("recorded-previous",seams.previous_allowed,prev);
 const removed=prev.map((xs,k)=>xs.filter(x=>!a[k].includes(x)));eq("removed-total",removed.flat().length,19);
 for(let k=0;k<4;k++){add("allowed-subset:"+k,a[k].every(x=>prev[k].includes(x)));add("allowed-unique:"+k,new Set(a[k]).size===a[k].length);}
 eq("seed-count",seams.seeds.length,361);
 const expectedSeeds=[];for(let k=0;k<4;k++)for(const y of removed[k])for(let z=0;z<19;z++)expectedSeeds.push(work.pairs[k].join(",")+","+y+","+z);
 const recordedSeeds=seams.seeds.map(s=>s.q.slice(3).join(","));
 eq("seed-domain-complete",recordedSeeds.slice().sort(),expectedSeeds.sort());
 for(let i=0;i<seams.seeds.length;i++){const s=seams.seeds[i];eq("seed-length:"+i,s.q.length,7);eq("seed-prefix:"+i,s.q.slice(0,3),[7,10,8]);eq("seed-w:"+i,s.w,s.q[3]);}
 const s9=[...by.get("seam9").full_declaration.matchAll(/\((6|7),\s*(\[[\d,\s]+\])\)/g)].map(m=>({w:Number(m[1]),q:JSON.parse(m[2])})),s13=lists(by.get("seam13")),s17=lists(by.get("seam17"));
 eq("literal-seam9",s9,seams.stages[0].outputs);eq("literal-seam13",s13,seams.stages[1].outputs.map(x=>x.q));eq("literal-seam17",s17,seams.stages[2].outputs.map(x=>x.q));eq("seam-counts",[s9.length,s13.length,s17.length],[405,462,525]);
 for(const [p,rs,len]of [[9,s9.map(x=>x.q),6],[13,s13,5],[17,s17,4]])for(let i=0;i<rs.length;i++){eq("seam-width:"+p+":"+i,rs[i].length,len);add("seam-domain:"+p+":"+i,rs[i].every(v=>v>=0&&v<=18));}
 for(let j=0;j<3;j++)eq("recorded-same-seam:"+j,seams.stages[j].outputs,seams.stages[j+1].source_rows);
 eq("recorded-windows",seams.stages.map(s=>({start:s.start,end:s.end,inputs:s.inputs,passing:s.passing,outputs:s.outputs.length})),work.windows);
 eq("recorded-terminal-empty",seams.stages[3].outputs,[]);
 for(let p=5;p<21;p++)add("step-index:"+p,new RegExp("step "+p+"\\b").test(by.get("row"+(p+1)).full_declaration));
 add("fourth11-bound",by.get("Gate9").full_declaration.includes("(row11 q a b).getD 3 0≤7"));
 for(const s of ["[6,7,9]","[6,7,14]","[12,15,9]","[9,5]"])add("terminal-gate:"+s,by.get("Gate17").full_declaration.includes(s));
 const indexed=by.get("indexed_refined_values").full_declaration;
 for(const s of ["phase5_certificate k y z A B C D previous selected g5","phase9_from_seam (branchW k) _ mem9 E F G H g9","phase13_from_seam _ mem13 I J K L g13","phase17_from_seam _ mem17 M N O P g17"])add("same-seam-composition:"+s,indexed.includes(s));
 for(const[i,n]of names.slice(-4).entries()){const d=by.get(n);add("wrapper-index:"+i,d.full_declaration.includes("exact indexed_refined_values "+i+" y z A B C D E F G H I J K L M N O P previous g5 g9 g13 g17"));eq("wrapper-previous:"+i,lists(d)[0],prev[i]);eq("wrapper-result:"+i,lists(d)[1],a[i]);}
 for(const[k,e]of Object.entries(evidence))eq("evidence-pin:"+k,H.textPin(e.raw),pin(e.identity));
 const edges=api.dependency_boundary.nodes.flatMap(n=>n.imports.map(to=>({from:n.module,to,kind:to.startsWith("P196.")?"project":"sdk"})));eq("edges",edges,api.dependency_boundary.edges);for(const e of edges)add("resolved:"+e.from+"->"+e.to,e.kind==="sdk"?e.to==="Std":sources.has(e.to));
 return {schema:"P196_SEVENTH_REFINED_PURE_STATIC_CHECKS_V1",scope:"Complete source/declaration/import/literal-table and recorded-diagnostic binding; no step or classifier/certificate evaluation.",checks:c,total:c.length,failed:c.filter(x=>!x.ok),numeric_search:0,lean_invocations:0,provider_invocations:0,certificate_evaluations:0};
}
