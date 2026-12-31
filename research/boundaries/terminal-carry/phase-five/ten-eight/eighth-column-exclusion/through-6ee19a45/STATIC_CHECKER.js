function checkEighthPure(api,work,seams,registry,H){
 const checks=[],findings=[];const ck=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)findings.push(name);},eq=(n,a,b)=>ck(n,H.equal(a,b));
 const raw=api.whole_sources[0].full_source,pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 const by=new Map(api.own_declarations.map(x=>[x.name,x])),sources=new Map(api.whole_sources.map(x=>[x.module,x]));
 eq("whole work",raw,work.source_text);eq("source identity",H.textPin(raw),api.subject.source);
 for(const s of api.whole_sources){eq("whole "+s.module,H.textPin(s.full_source),pin(s.source));eq("imports "+s.module,[...s.full_source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),s.imports);if(s.module!==api.subject.module){const r=registry.find(x=>x.module===s.module);ck("accepted "+s.module,!!r);if(r)eq("accepted exact "+s.module,r.source,pin(s.source));}}
 for(const d of [...api.own_declarations,...api.retained_defining_contracts]){
  const s=sources.get(d.module),id=d.module+"."+d.name;ck("whole supplier "+id,!!s);
  if(s){eq("declaration source "+id,pin(d.source),pin(s.source));eq("declaration span "+id,s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length),d.full_declaration);eq("declaration content "+id,H.textPin(d.full_declaration),pin(d.declaration_identity));ck("full type "+id,d.full_declaration.startsWith(d.full_type));}
 }
 const names=["phase5_certificate","phase9_certificate","phase13_certificate","phase17_certificate","phase21_certificate","phase9_from_seam","phase13_from_seam","phase17_from_seam","phase21_from_seam","indexed_impossible","excluded_index","indexed_refined_values","six_one_refined_values","six_six_refined_values","seven_one_refined_values","seven_five_refined_values"];
 eq("ordered audits",[...raw.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),names);
 for(const a of api.subject.audits){ck("public audited "+a.name,by.get(a.name)?.visibility==="public");eq("qualified audit "+a.name,a.expected_output_name,api.namespace+"."+a.name);}
 eq("counts",api.counts,{own_named_declarations:55,own_anonymous_instances:5,own_total_declarations:60,retained_declarations:92,whole_sources:7,audits:16});
 ck("no proof escapes",!/\b(sorry|admit|sorryAx|native_decide|unsafe)\b/.test(raw)&&!/^axiom\b/m.test(raw));eq("six kernel certificates",(raw.match(/decide \+kernel/g)||[]).length,6);
 const lists=d=>[...d.full_declaration.matchAll(/\[[0-9,\s]+\]/g)].map(x=>JSON.parse(x[0]));
 eq("prior29",lists(by.get("previousAllowed")),work.previous_allowed);eq("retained20",lists(by.get("allowed")),work.allowed);
 eq("twenty entries",work.allowed.flat().length,20);eq("twenty nine prior",work.previous_allowed.flat().length,29);
 const bad=work.previous_allowed.flatMap((xs,k)=>xs.filter(y=>!work.allowed[k].includes(y)).map(y=>[...work.pairs[k],y]));
 eq("exact nine exclusions",bad,work.bad_cases);eq("bad cases diagnostic",bad,seams.bad_cases);
 const seeds=[];for(const [w,x,y]of bad)for(let z=0;z<19;z++)for(let r=0;r<19;r++)seeds.push({w,q:[7,10,8,w,x,y,z,r]});
 eq("3249 complete initial rows",seeds,seams.seeds);eq("initial count",seeds.length,3249);
 const q9=[...by.get("seam9").full_declaration.matchAll(/\((6|7),\s*(\[[\d,\s]+\])\)/g)].map(x=>({w:Number(x[1]),q:JSON.parse(x[2])}));
 eq("literal seam9",q9,seams.stages[0].outputs);
 const tables=[q9.map(x=>x.q),...["seam13","seam17","seam21"].map(n=>lists(by.get(n)))];
 for(let i=0;i<4;i++){eq("literal seam "+i,tables[i],seams.stages[i].outputs.map(x=>x.q));ck("unique seam "+i,new Set(tables[i].map(x=>x.join(","))).size===tables[i].length||i===0);for(let j=0;j<tables[i].length;j++){eq("width "+i+":"+j,tables[i][j].length,7-i);ck("domain "+i+":"+j,tables[i][j].every(v=>Number.isInteger(v)&&v>=0&&v<=18));}eq("same next seam "+i,seams.stages[i].outputs,seams.stages[i+1].source_rows);}
 eq("seam counts",tables.map(x=>x.length),[1223,1941,2922,3]);eq("terminal contradiction",seams.stages[4].outputs,[]);
 eq("window evidence",work.windows,seams.stages.map(x=>({start:x.start,end:x.end,inputs:x.inputs,passing:x.passing,outputs:x.outputs.length})));
 for(let t=5;t<25;t++)ck("step index "+t,new RegExp("\\bstep "+t+"\\b").test(by.get("row"+(t+1)).full_declaration));
 for(const v of ["[18,11]","[16,11]","[14,3]","[8,12,10]","[8,12,14]"])ck("final gate "+v,by.get("Gate21").full_declaration.includes(v));
 ck("phase11 fourth bound",by.get("Gate9").full_declaration.includes("(row11 q a b).getD 3 0≤7"));
 for(const v of ["[6,7,9]","[6,7,14]","[12,15,9]","[9,5]"])ck("phase17 gate "+v,by.get("Gate17").full_declaration.includes(v));
 const main=by.get("indexed_impossible").full_declaration;
 for(const v of ["phase5_certificate k z r A B C D g5","phase9_from_seam (branchW k) _ mem9 E F G H g9","phase13_from_seam _ mem13 I J K L g13","phase17_from_seam _ mem17 M N O P g17","phase21_from_seam _ mem21 Q R S T g21"])ck("exact seam composition "+v,main.includes(v));
 const refine=by.get("indexed_refined_values").full_declaration;
 ck("finite excluded index tied",refine.includes("excluded_index k y previous selected")&&refine.includes("indexed_impossible j z r A B C D E F G H I J K L M N O P Q R S T"));
 for(const n of ["g5","g9","g13","g17","g21"])ck("same triple rewrite "+n,refine.includes("(by simpa only [hw,hx,hy] using "+n+")"));
 const edges=api.dependency_boundary.nodes.flatMap(n=>n.imports.map(to=>({from:n.module,to,kind:to.startsWith("P196.")?"project":"sdk"})));eq("complete edges",edges,api.dependency_boundary.edges);for(const e of edges)ck("resolved import "+e.from+" -> "+e.to,e.kind==="sdk"?e.to==="Std":sources.has(e.to));
 return {schema:"P196_EIGHTH_PURE_AUTHOR_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"CLOSED_SOURCE_ONLY",check_count:checks.length,findings,checks,scope:"Exact declaration/source/import/finite-domain/literal-table joins; no transition or Lean certificate evaluation in this checker.",lean_invocations:0,provider_invocations:0};
}
