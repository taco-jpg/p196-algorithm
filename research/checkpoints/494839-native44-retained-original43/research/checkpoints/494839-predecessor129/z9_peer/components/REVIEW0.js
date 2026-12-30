function compareZ9Sources(H,files,index,graph,prior,apiSources){
 const checks=[],sources=[],declarations=[],calledAPIs=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),p3=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const ck=(id,pass)=>checks.push({id,pass:!!pass});
 function parse(s,module){
  const starts=[...s.matchAll(/^(?:(private|protected)\s+)?(theorem|def|abbrev|structure)\s+([A-Za-z0-9_'.]+)/gm)];
  return starts.map((m,i)=>{
   let end=starts[i+1]?.index??s.length;
   for(const mark of ["\n#print axioms","\nend "]){const n=s.indexOf(mark,m.index);if(n>=0&&n<end)end=n;}
   let full=s.slice(m.index,end).trimEnd();
   for(;;){const n=full.lastIndexOf("/--");if(n<0||!/^\/--[\s\S]*?-\/\s*$/.test(full.slice(n)))break;full=full.slice(0,n).trimEnd();}
   full+="\n";let k=full.indexOf(" := by");if(k<0)k=full.indexOf(" :=");if(k>=0)k++;
   const type=k<0?full:full.slice(0,k),body=k<0?"":full.slice(k),n=full.indexOf("\n  |");
   return{module,name:m[3],kind:m[2],visibility:m[1]||"public",complete:H.pin(full),type:H.pin(type),body:H.pin(body),full_type:type,full_body:body,independent_header:n>=0&&(k<0||n<k)?full.slice(0,n):type};
  });
 }
 const selected=new Map(graph.selected_sources.map(x=>[x.module,x])),owned=new Set(index.files.map(x=>x.module)),original=new Set(graph.original_modules);
 ck("exact54owned",owned.size===54&&index.file_count===54&&index.status==="COMPLETE54_SOURCE_BODIES_ALL_NOT_INVOKED");
 ck("exact57selected",selected.size===57&&graph.counts.subjects===57&&graph.counts.reused_pending===3&&graph.counts.owned_new===54);
 ck("exact228original285graph",original.size===228&&Object.keys(graph.graph).length===285&&graph.counts.original_modules===228&&graph.counts.total_modules===285);
 ck("external_and_unresolved",eq(graph.external,["Lean.Elab.ElabRules","Std"])&&eq(graph.unresolved,[]));
 let ownedPrints=0,pendingPrints=0;
 for(const [module,row]of selected){
  const text=files[module],pins=H.pin(text),isOwned=owned.has(module),record=index.files.find(x=>x.module===module);
  ck("hash:"+module,eq(pins,p3(row))&&(!record||eq(pins,p3(record))));
  const imports=[...text.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),options=[...text.matchAll(/^set_option ([^\n]+)$/gm)].map(m=>m[1]),prints=[...text.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1]),decs=parse(text,module);
  ck("imports:"+module,eq(imports,graph.graph[module]));
  ck("namespace:"+module,text.includes("namespace "+module.replace(/^P196\./,"")+"\n")&&text.includes("end "+module.replace(/^P196\./,"")));
  ck("options:"+module,options.includes("autoImplicit false")&&options.includes("Elab.async false"));
  const clean=text.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  ck("no_escape:"+module,!/\b(?:sorry|admit|axiom|native_decide|implemented_by|unsafe)\b/.test(clean));
  ck("supported_top_level:"+module,!/^(?:instance|opaque|elab|syntax|macro|inductive|class|noncomputable|mutual)\b/m.test(clean));
  ck("status:"+module,row.status===(isOwned?"OWNED_NEW_SOURCE_NOT_INVOKED":"REUSED_PENDING_SOURCE_NOT_ACCEPTED"));
  ck("unique_declarations:"+module,new Set(decs.map(d=>d.name)).size===decs.length);
  for(const d of decs){ck("complete_definition:"+module+"."+d.name,d.full_body.startsWith(":=")||d.independent_header!==d.full_type);declarations.push(d);}
  for(const n of prints)ck("print:"+module+"."+n,decs.some(d=>d.name===n&&d.kind==="theorem"&&d.visibility==="public"));
  sources.push({module,source:pins,status:row.status,imports,options,prints,declarations:decs.length});
  if(isOwned)ownedPrints+=prints.length;else pendingPrints+=prints.length;
 }
 ck("pending_exact3",eq(index.pending_prior_sources.map(x=>[x.module,x.git_blob]),graph.selected_sources.filter(x=>!owned.has(x.module)).map(x=>[x.module,x.git_blob])));
 ck("original_selected_disjoint",[...original].every(n=>!selected.has(n))&&Object.keys(graph.graph).every(n=>original.has(n)||selected.has(n)));
 ck("225_prior_imports",Object.keys(prior.imports).length===225);
 for(const [n,im]of Object.entries(prior.imports))ck("preserved_imports:"+n,eq(graph.graph[n],im)&&original.has(n));
 const extras=graph.original_modules.filter(n=>!Object.hasOwn(prior.imports,n));
 ck("exact3_original_extras",eq(extras,["P196.W20ScalarT240.CyclicPrefixPhysical","P196.W20ScalarT240.Terminal53ResidualFirstLeaf","P196.W20ScalarT240.CyclicPrefixPortTransport"]));
 for(const n of extras){const a=apiSources.find(x=>x.module===n);ck("original_extra_imports:"+n,!!a&&eq([...a.text.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),graph.graph[n]));}
 const seen=new Set(original);
 ck("build_order_members",graph.selected_build_order.length===57&&new Set(graph.selected_build_order).size===57&&graph.selected_build_order.every(n=>selected.has(n)));
 for(const n of graph.selected_build_order){ck("build_dependency:"+n,graph.graph[n].every(x=>seen.has(x)||graph.external.includes(x)));seen.add(n);}
 const color={},cycle=[];
 function visit(n){if(color[n]===1){cycle.push(n);return;}if(color[n]===2)return;color[n]=1;for(const d of graph.graph[n]||[])if(Object.hasOwn(graph.graph,d))visit(d);color[n]=2;}
 for(const n of Object.keys(graph.graph))visit(n);
 ck("full_graph_acyclic",cycle.length===0);
 for(const a of apiSources){
  ck("api_source:"+a.module,eq(H.pin(a.text),p3(a.pin)));
  const ds=parse(a.text,a.module);
  for(const name of a.names){const d=ds.find(x=>x.name===name);ck("api_declaration:"+a.module+"."+name,!!d);if(d)calledAPIs.push({...d,source:p3(a.pin),status:a.status||"EXISTING_SOURCE_INTERFACE"});}
 }
 return{schema:"p196-z9-independent-full-source-api-inventory-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL",checks,sources,declarations,called_apis:calledAPIs,counts:{owned_sources:54,reused_pending_sources:3,owned_declarations:declarations.filter(x=>owned.has(x.module)).length,pending_declarations:declarations.filter(x=>!owned.has(x.module)).length,owned_axiom_commands:ownedPrints,pending_axiom_commands:pendingPrints,called_api_declarations:calledAPIs.length,original_import_nodes:228,total_import_nodes:285},qualification:"Complete UTF-8 source and declaration identity review; lexical declaration records are not a Lean parser. Existing and pending interfaces are explicit. No Lean, kernel, model, transition, census, object payload, or original artifact was executed."};
}
