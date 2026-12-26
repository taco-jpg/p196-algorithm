function buildSevenProjection(I,H){
 const stable=v=>Array.isArray(v)?"["+v.map(stable).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}":JSON.stringify(v);
 const eq=(a,b)=>stable(a)===stable(b),checks=[];
 const check=(name,ok,detail)=>{checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(name);};
 const selected=new Set(I.original_graph.value.original_records.map(x=>x.module));
 const foundation=I.basis.value.foundation_bundle.selected.filter(x=>selected.has(x.module));
 const oldObjects=I.basis.value.original_objects.filter(x=>selected.has(x.module));
 check("exact old86",selected.size===86);check("exact foundation50",foundation.length===50);check("exact old object36",oldObjects.length===36);
 const originalByModule=new Map([...foundation,...oldObjects].map(x=>[x.module,x]));
 const imports={};
 for(const g of I.original_graph.value.original_records){
   check("preserved whole original record "+g.module,eq(g.record,originalByModule.get(g.module)),{record_pin:H.pin(JSON.stringify(g.record,null,2)+"\n")});
   check("preserved exact original imports "+g.module,eq(g.imports,I.basis.value.imports[g.module]));
   imports[g.module]=g.imports;
 }
 const subjects=I.sources.map((s,i)=>{
   const plan=I.plan.subjects[i],sourceImports=[...s.text.matchAll(/^import[ \t]+(.+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)),rawPrints=[...s.text.matchAll(/^#print[ \t]+axioms[ \t]+([A-Za-z0-9_'.]+)[ \t]*$/gm)].map(m=>m[1]),namespaces=[...s.text.matchAll(/^namespace[ \t]+([^\s]+)[ \t]*$/gm)].map(m=>m[1]);
   check("single exact namespace "+s.module,namespaces.length===1&&namespaces[0]===s.module.slice(5));
   const prints=rawPrints.map(n=>n.startsWith("W20ScalarT240.")?n:namespaces[0]+"."+n);
   check("source complete identity "+s.module,eq(H.pin(s.text),s.pin));
   check("source plan exact "+s.module,eq(s.pin,plan.source));
   check("source actual imports "+s.module,eq(sourceImports,plan.imports));
   check("source actual print order "+s.module,eq(prints,plan.axiom_commands));
   check("source committed exact "+s.module,eq(I.source_readbacks[i].pin,s.pin)&&I.source_readbacks[i].full_committed_text_readback===true);
   imports[s.module]=sourceImports;
   return {module:s.module,source:s.pin,stored_source:"source/"+s.module.replace(/\./g,"/")+".lean.txt",prior_status:"NOT_INVOKED",status:"FULL_SOURCE_PEER_PASS_NOT_INVOKED",imports:sourceImports,axiom_commands:prints,source_peer:s.peer_binding.peer,source_comparison:s.peer_binding.comparison,...(s.peer_binding.index?{source_index:s.peer_binding.index}:{}),full_source_readback:true,committed_source:{commit:I.checkpoint.commit,path:s.committed.path,...s.pin}};
 });
 const std=I.appended_std2_row,oldStd=I.original_graph.value.new_sources.find(x=>x.module===std.module);
 check("passed Std source is exact original source",eq(std.source,oldStd.source));
 check("Std has only Std import",eq(oldStd.imports,["Std"]));
 imports[std.module]=oldStd.imports;
 const roots=subjects.map(x=>x.module),done=new Set(),active=new Set(),topological=[],external=new Set();
 function visit(n){if(!n.startsWith("P196.")){external.add(n);return;}check("resolved graph node "+n,Object.prototype.hasOwnProperty.call(imports,n));if(done.has(n))return;check("acyclic "+n,!active.has(n));active.add(n);for(const d of imports[n])visit(d);active.delete(n);done.add(n);topological.push(n);}
 for(const n of roots)visit(n);
 check("94 total nodes",done.size===94);check("seven ordered subjects",subjects.length===7);check("16 exact prints",subjects.reduce((a,s)=>a+s.axiom_commands.length,0)===16);
 check("every original reachable",[...selected,std.module].every(n=>done.has(n)));
 check("no extra unreachable import node",Object.keys(imports).length===94&&Object.keys(imports).every(n=>done.has(n)));
 const active103=new Set(I.baseline.value.subjects.map(x=>x.module)),overlap=[...done].filter(n=>active103.has(n));
 check("zero active103 overlap",overlap.length===0);
 check("unused two-row Std excluded",![...done].some(n=>n.endsWith(".ClockZeroTwoRowSuffixFinite")));
 const subjectIndex=new Map(subjects.map((s,i)=>[s.module,i]));
 check("subject order dependency valid",subjects.every((s,i)=>s.imports.every(n=>!subjectIndex.has(n)||subjectIndex.get(n)<i)));
 check("historical prior_official exact",eq(I.baseline.value.prior_official,I.basis.value.prior_official));
 check("foundation transport metadata exact",eq({...I.baseline.value.foundation_bundle,selected:[]},{...I.basis.value.foundation_bundle,selected:[]}));
 const rows=[...oldObjects,std];
 const originalRecords=I.original_graph.value.original_records.map(x=>({module:x.module,imports:x.imports,record:x.record,origin:I.basis.pin}));
 originalRecords.push({module:std.module,imports:["Std"],record:std,origin:I.std2_api});
 const projection={schema:"p196-clock-boundary-seven-source-original-inventory-v1",status:"FROZEN_METADATA_ONLY_SEVEN_SOURCES_EXACT_IMPORTS",ready:false,repository:"taco-jpg/p196-algorithm",source_checkpoint:I.checkpoint.commit,source_checkpoint_provenance:I.checkpoint,assessment:I.assessment.pin,original_basis:I.basis.pin,retained_original_graph:I.original_graph.pin,scope:{subjects:7,original_dependencies:87,accepted191_dependencies:50,other_original_dependencies:37,total_modules:94,new_source_axiom_commands:16,old_source_compiles:0,old_proof_replays:0,old_object_keys_recomputed:0,diagnostic_object_adoption:0,ledger_adoption:false,canonical_acceptance:false},subjects,imports,external:[...external].sort(),topological_order:topological,original_records:originalRecords,foundation_modules:foundation.map(x=>x.module),selected_official_modules:[],selected_std2_modules:[std.module],std2_consumer_api:I.std2_api,source_reviews:subjects.map(s=>({module:s.module,source:s.source,review:s.source_peer,comparison:s.source_comparison,...(s.source_index?{index:s.source_index}:{})})),excluded:{active103_overlap:overlap,unused_std2_module:"P196.W20ScalarT240.ClockZeroTwoRowSuffixFinite"},qualification:"Source/import and retained-record metadata only. Seven sources remain NOT_INVOKED. Eighty-six original records and their import lists are preserved byte-for-value from the historical basis; the single appended Std2 success retains its original qualifications and requires bounded gzip/raw identity verification before reuse. No mathematical model, proof, compiler, object payload, archive, original action log or artifact was invoked or acquired."};
 return {projection,foundation,oldObjects,original_objects:rows,checks,counts:{checks:checks.length,failed:checks.filter(x=>!x.pass).length,subjects:7,originals:87,total:94,prints:16},source_comparisons:subjects.map((s,i)=>({module:s.module,source:s.source,imports:s.imports,axiom_commands:s.axiom_commands,committed_source:s.committed_source,complete_source_identity_verified:true}))};
}
