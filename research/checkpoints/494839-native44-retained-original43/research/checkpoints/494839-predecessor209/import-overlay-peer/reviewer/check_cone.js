function checkCoreEntryCones(B,H){
 const checks=[],add=(id,pass,detail)=>checks.push({id,pass:!!pass,detail}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),G=B.graphs,P=B.prints,O=B.originals;
 const by=new Map(G.records.map(r=>[r.module,r])),pm=new Map(P.records.map(r=>[r.module,r])),om=new Map(O.records.map(r=>[r.module,r]));
 const containerPins=Object.fromEntries(Object.entries(B.containers).map(([k,v])=>[k,H.pin(v.text)]));
 add("unique-graph-records",by.size===G.records.length,{count:by.size});
 add("unique-print-records",pm.size===P.records.length,{count:pm.size});
 add("unique-original-records",om.size===167&&O.mismatches.length===0,{count:om.size});
 const union=new Set(),scopes=[];
 for(const root of G.roots){
  const visited=new Set(),visiting=new Set(),order=[],external=new Set(),missing=[];
  function walk(n){if(!n.startsWith("P196.")){external.add(n);return;}if(!by.has(n)){missing.push(n);return;}if(visiting.has(n))throw Error("Cycle "+n);if(visited.has(n))return;visiting.add(n);for(const d of by.get(n).imports)walk(d);visiting.delete(n);visited.add(n);order.push(n);}
  walk(root.root);for(const n of visited)union.add(n);
  add("exact-dfs-build-order:"+root.root,eq(order,root.order),{resolved:order.length});
  add("zero-missing:"+root.root,missing.length===0&&eq(root.missing,[]),missing);
  add("external-standard-imports:"+root.root,eq([...external].sort(),[...root.external].sort()),[...external].sort());
  const pos=new Map(root.order.map((n,i)=>[n,i]));for(const n of root.order)for(const d of by.get(n).imports.filter(x=>x.startsWith("P196.")))add("import-precedes:"+root.root+":"+n+"->"+d,pos.has(d)&&pos.get(d)<pos.get(n),null);
  const originals=root.order.filter(n=>om.has(n)),subjects=root.order.filter(n=>!om.has(n)),printCount=subjects.reduce((s,n)=>s+(pm.get(n)?.printed_declarations.length??0),0),scope=G.native_scope.find(x=>x.root===root.root);
  add("count-scope:"+root.root,scope.total_modules===order.length&&scope.original_imports===originals.length&&scope.remaining_source_records===subjects.length&&scope.printed_declarations===printCount&&scope.launchable===false,{modules:order.length,originals:originals.length,sources:subjects.length,prints:printCount});
  add("print-scope-same:"+root.root,eq(P.scope.find(x=>x.root===root.root),scope),scope);
  add("all-source-prints-present:"+root.root,subjects.every(n=>pm.has(n)&&Array.isArray(by.get(n).prints)),null);
  add("original-set-exact:"+root.root,originals.length===167&&O.records.every(r=>visited.has(r.module)),null);
  scopes.push({root:root.root,modules:order.length,originals:originals.length,sources:subjects.length,prints:printCount});
 }
 add("graph-exact-two-root-union",eq([...union].sort(),[...by.keys()].sort()),{union:union.size,records:by.size});
 add("prints-exact-nonoriginal-union",eq([...pm.keys()].sort(),[...by.keys()].filter(n=>!om.has(n)).sort()),{prints:pm.size});
 for(const [n,r]of by){
  add("record-source-pin:"+n,/^[a-f0-9]{64}$/.test(r.source.sha256)&&((/^[a-f0-9]{40}$/.test(r.source.git_blob)&&Number.isInteger(r.source.bytes)&&r.source.bytes>0)||(Object.keys(r.source).length===1&&om.has(n)&&om.get(n).record.source_sha256===r.source.sha256&&om.get(n).new_source_compile_requested===false)),r.source);
  add("declared-imports-unique:"+n,new Set(r.imports).size===r.imports.length,r.imports);
  if(om.has(n)){const o=om.get(n);add("original-source-match:"+n,eq(o.source,r.source)&&r.original_reuse_module===n&&r.prints===null&&r.prints_status==="IMPORT_ONLY_NO_REPRINT_REQUEST",null);}
  else{const p=pm.get(n);add("print-source-join:"+n,!!p&&eq(p.source,r.source)&&eq(p.printed_declarations,r.prints)&&r.original_reuse_module===null,null);add("print-namespace-qualified:"+n,r.prints.every(x=>x.startsWith("W20ScalarT240.")||x.startsWith("P196.")),{prints:r.prints.length});}
 }
 const pointer=(o,p)=>p==="/"||p===""?o:p.split("/").slice(1).map(s=>s.replace(/~1/g,"/").replace(/~0/g,"~")).reduce((v,k)=>v[k],o);
 for(const r of O.records){
  const c=B.containers[r.evidence.container.git_blob],old=pointer(c.value,r.evidence.json_pointer);
  add("whole-original-row-exact:"+r.module,eq(old,r.record),r.evidence);
  add("original-container-exact:"+r.module,eq(containerPins[r.evidence.container.git_blob],r.evidence.container),r.evidence.container);
  const source=old.source||{sha256:old.source_sha256};add("original-source-content-exact:"+r.module,source.sha256===r.source.sha256&&(!source.git_blob||source.git_blob===r.source.git_blob),null);
  add("raw-gate-and-no-recompile:"+r.module,typeof r.raw_gate==="string"&&r.raw_gate.length>0&&r.new_source_compile_requested===false,{raw_gate:r.raw_gate,qualification:r.qualification});
  const originalImports=c.value.imports?.[r.module];if(originalImports)add("original-import-list:"+r.module,eq(originalImports,by.get(r.module).imports),originalImports);
 }
 const gaps=O.native195_unadopted_history;
 add("exact-19-gap-set",gaps.length===19&&eq(gaps.map(r=>r.module).sort(),G.qualifications.native195_successful_processes_not_adopted_as_originals.slice().sort()),{gaps:gaps.length});
 for(const h of gaps){const r=by.get(h.module);add("gap-never-original:"+h.module,!!r&&!om.has(h.module)&&r.original_reuse_module===null&&h.native195_qualification_gap.adopted_as_original===false&&h.conditional_import_override===null&&h.source_record.current_accepted_original_binding===false,null);add("gap-source-imports-exact:"+h.module,eq(h.source_record.source,r.source)&&eq(h.imports,r.imports)&&eq(h.native195_qualification_gap.source,r.source),null);add("gap-process-preserved:"+h.module,h.native195_qualification_gap.prior_execution.returncode===0&&h.native195_qualification_gap.qualification.includes("global"),h.native195_qualification_gap.qualification);}
 for(const item of B.printSources){
  const f=B.files[item.pin.git_blob],r=by.get(item.module),p=pm.get(item.module),raw=[...f.text.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1]),ns=f.text.match(/^namespace\s+(\S+)/m)?.[1];
  const qualified=raw.map(n=>n.startsWith("W20ScalarT240.")||n.startsWith("P196.")?n:ns+"."+n),im=[...f.text.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]);
  add("whole-source-print-pin:"+item.module,eq(H.pin(f.text),item.pin)&&eq(item.pin,r.source),item.pin);
  add("whole-source-imports:"+item.module,eq(im,r.imports),im);
  add("whole-source-prints:"+item.module,eq(qualified,p.printed_declarations),{namespace:ns,raw,qualified});
 }
 for(const s of B.overlay.sources){const r=by.get(s.module);if(r)add("current-overlay-graph-binding:"+s.module,eq(s.source,r.source)&&eq(s.imports,r.imports)&&eq(s.printed_declarations,r.prints),s.source);}
 const forward=om.get("P196.W20ScalarT240.ActualPrefixForward");
 add("historical-forward-not-silently-promoted",forward.record.qualification==="ORIGINAL_QUALIFIED_PASS"&&forward.evidence.container.git_blob==="f2744fd1921ad8edc39701e3264bbeb56151f5f2",forward.raw_gate);
 add("graph-qualification-gates",G.qualifications.zero_missing_imports_is_source_metadata_only===true&&G.qualifications.source_typechecking_not_observed===true&&G.qualifications.original_installation_required===true&&G.qualifications.native_calls===0,null);
 return {schema:"p196-core-entry-overlay-import-cone-independent-comparison-v1",status:checks.every(x=>x.pass)?"PASS_METADATA_ONLY":"CHECK_FAILURE",counts:{checks:checks.length,failed:checks.filter(x=>!x.pass).length,graph_records:by.size,originals:om.size,source_print_records:pm.size,independent_whole_header_reads:B.printSources.length,gap_history:gaps.length},scopes,checks,execution:{predicates:0,native:0,old_attempts:0,object_decode:0}};
}