function project103(input,H) {
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),clone=x=>JSON.parse(JSON.stringify(x)),checks=[],check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const sources=[],texts={},qualified=name=>name.startsWith("W20ScalarT240.")?name:null;
 for(const x of input.actuals){
  const ns=x.text.match(/^namespace (\S+)$/m)?.[1],module="P196."+ns;
  check("actual source pin "+module,same(H.pin(x.text),x.pin));
  check("actual namespace module "+module,ns&&x.expected_module===module);
  const imports=[...x.text.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  const local=[...x.text.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),axiom_commands=local.map(n=>qualified(n)||ns+"."+n);
  const row={module,stored_source:"source/"+module.replaceAll(".","/")+".lean.txt",source:x.pin,prior_status:"NOT_INVOKED",imports,axiom_commands,source_reviews:x.source_reviews,group:"actual_suppliers"};
  sources.push(row);texts[module]=x.text;
 }
 for(const [label,index,generated,peer]of input.finite_groups){
  check(label+" full source count",index.files.length===generated.files.length);
  for(const row of index.files){
   const g=generated.files.find(x=>x.module===row.module);if(!g)throw Error("missing frozen source "+row.module);
   const ns=g.text.match(/^namespace (\S+)$/m)?.[1];
   const imports=[...g.text.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
   const prints=[...g.text.matchAll(/^#print axioms (\S+)$/gm)].map(m=>qualified(m[1])||ns+"."+m[1]);
   check(label+" exact source "+row.module,same(H.pin(g.text),row.source));
   check(label+" imports "+row.module,same(imports,row.imports));
   check(label+" prints "+row.module,same(prints,row.axiom_commands));
   check(label+" source status "+row.module,row.prior_status==="NOT_INVOKED");
   sources.push({module:row.module,stored_source:row.path,source:clone(row.source),prior_status:row.prior_status,imports:clone(row.imports),axiom_commands:clone(row.axiom_commands),source_reviews:[peer],group:label});
   texts[row.module]=g.text;
  }
 }
 const modules=sources.map(x=>x.module),newSet=new Set(modules);check("103 unique subject modules",sources.length===103&&newSet.size===103);
 check("five plus50 plus48 order",sources.slice(0,5).every(x=>x.group==="actual_suppliers")&&sources.slice(5,55).every(x=>x.group==="finite50")&&sources.slice(55).every(x=>x.group==="finite48"));
 const graph=clone(input.pool.value.imports);for(const row of sources)graph[row.module]=clone(row.imports);
 const oldRows=new Map(input.pool.value.foundation_bundle.selected.concat(input.pool.value.original_objects).map(x=>[x.module,x]));
 const seen=new Set(),active=new Set(),order=[],external=new Set(),missing=[],cycles=[];
 function visit(m){
  if(m==="Std"||m==="Lean"||m.startsWith("Std.")||m.startsWith("Lean.")){external.add(m);return;}
  if(active.has(m)){cycles.push(m);return;}if(seen.has(m))return;
  if(!graph[m]){missing.push(m);return;}active.add(m);
  for(const d of graph[m])visit(d);
  active.delete(m);seen.add(m);order.push(m);
 }
 for(const m of modules)visit(m);
 check("no unresolved imports",missing.length===0,{missing});
 check("acyclic exact closure",cycles.length===0,{cycles});
 const originals=order.filter(m=>!newSet.has(m));
 check("every old import has unchanged original row",originals.every(m=>oldRows.has(m)),{missing:originals.filter(m=>!oldRows.has(m))});
 for(const m of originals)check("complete original import list preserved "+m,same(graph[m],input.pool.value.imports[m]));
 const pos=new Map(modules.map((m,i)=>[m,i]));
 for(const row of sources)check("subject prerequisites already available "+row.module,row.imports.every(m=>!newSet.has(m)||pos.get(m)<pos.get(row.module)));
 const forbidden=["Terminal20TwelvePhase27Guard","Terminal22N12ThirteenParameters","Terminal22N12OneCoefficientRestriction","Terminal22N12ElevenZeroCut","Terminal22TenOneNineCut","Terminal22ThirteenSeventyThree"];
 for(const name of forbidden)check("excluded actual pending "+name,!seen.has("P196.W20ScalarT240."+name));
 check("no actual new228 or original h36 composition",![...seen].some(m=>/ExtraTwelve|ExtraTwelveCut/.test(m)));
 check("finite50 closed independent peer bound",same(input.peer_bindings.finite50.value.source_index,input.provenance.finite50_source_index)&&input.peer_bindings.finite50.value.counts.failed===0&&input.peer_bindings.finite50.value.reviewer==="frontier_audit");
 check("finite48 closed independent peer bound",same(input.peer_bindings.finite48.value.source_index,input.provenance.finite48_source_index)&&input.peer_bindings.finite48.value.reviewer==="root"&&input.peer_bindings.finite48.value.checks===991);
 check("scaffold and late78 exact peer subjects",same(input.peer_bindings.scaffold.value.subjects.scaffold,sources[0].source)&&same(input.peer_bindings.scaffold.value.subjects.late78,sources[1].source));
 check("incoming11 exact full dependency peer binding",input.peer_bindings.incoming11.value.source_statuses.incoming_e7dd==="NOT_INVOKED");
 check("incoming12 independent source peer",same(input.peer_bindings.bridge12.value.source,sources[3].source)&&input.peer_bindings.bridge12.value.checks.every(x=>x.pass));
 check("fixed incoming independent source peer",same(input.peer_bindings.fixed.value.source,sources[4].source)&&input.peer_bindings.fixed.value.verification.failed===0);
 const counts={subjects:sources.length,prints:sources.reduce((n,x)=>n+x.axiom_commands.length,0),original_imports:originals.length,foundation_originals:originals.filter(m=>input.pool.value.foundation_bundle.selected.some(x=>x.module===m)).length,other_originals:originals.filter(m=>input.pool.value.original_objects.some(x=>x.module===m)).length,total_repository_modules:seen.size,actual_subjects:5,finite50:50,finite48:48};
 check("63 exact print commands",counts.prints===63);
 const ordered_imports=Object.fromEntries(order.map(m=>[m,graph[m]]));
 const original_records=originals.map(m=>clone(oldRows.get(m)));
 const projection={schema:"p196-incoming-finite103-source-import-projection-v1",status:"SOURCE_READY_EXACT_103_NO_EXECUTABLE_OR_READINESS",repository:"taco-jpg/p196-algorithm",counts,subjects:sources,imports:ordered_imports,external:[...external].sort(),original_records,original_pool:input.pool.pin,source_reviews:input.source_reviews,source_provenance:input.provenance,compile_order:modules,excluded_pending_actual_modules:forbidden.map(n=>"P196.W20ScalarT240."+n),scope_notes:["Five exact actual suppliers followed by50 V11 finite modules and48 TenOneNine finite modules; all103 remain NOT_INVOKED.","Original imports are projected byte-for-value from the frozen original pool. No old proof compilation, payload read, object decode or new original acquisition occurred.","No phase27/B31/79/74/929/73 actual dependency is in this closure. New228 source work is outside this projection.","This source/import/axiom projection is not a controller, restoration authorization or readiness activation. Runtime owns original-object transport/authentication and the executable cohort."],execution:{Lean_invocations:0,model_calls:0,payload_reads:0,artifact_acquisitions:0,refs:0}};
 return {projection,comparison:{schema:"p196-finite103-source-import-projection-comparison-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",counts:{checks:checks.length,failed:checks.filter(c=>!c.pass).length,...counts},checks,complete_originals:original_records,exact_imports:ordered_imports,subject_order:modules,original_order:originals,external:[...external].sort(),source_text_reads:"Reused frozen exact source texts; newly fetched late78 only. No proof/model evaluation.",read_payloads:false}};
}