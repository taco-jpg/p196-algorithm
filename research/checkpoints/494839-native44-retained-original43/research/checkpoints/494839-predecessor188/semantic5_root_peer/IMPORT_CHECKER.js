function checkImports(cl,readiness,texts,sourceMap){
 const out=[]; const c=(label,ok)=>out.push({label,pass:!!ok}); const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const records=new Map(cl.records.map(x=>[x.module,x]));
 for(const k of ["suffix","combined"]){
  const seen=new Set(),visiting=new Set(),missing=new Set();let cycle=false;
  function walk(m){if(!m.startsWith("P196."))return;if(visiting.has(m)){cycle=true;return;}if(seen.has(m))return;
   if(!cl.graph[m]){missing.add(m);return;}visiting.add(m);for(const q of cl.graph[m])walk(q);visiting.delete(m);seen.add(m);}
  for(const m of cl[k].roots)walk(m);
  c(k+":closed-and-acyclic",!cycle&&missing.size===0);
  c(k+":exact-nodes",eq([...seen].sort(),[...cl[k].nodes].sort()));
  c(k+":order-is-permutation",eq([...new Set(cl[k].order)].sort(),[...seen].sort())&&cl[k].order.length===seen.size);
  const pos=new Map(cl[k].order.map((m,i)=>[m,i]));
  for(const m of seen)c(k+":topological:"+m,cl.graph[m].every(q=>!q.startsWith("P196.")||pos.get(q)<pos.get(m)));
 }
 c("record-module-bijection",records.size===550&&eq([...records.keys()].sort(),Object.keys(cl.graph).sort()));
 for(const r of cl.records)c("record-imports:"+r.module,eq(r.imports,cl.graph[r.module]));
 for(const old of readiness.originals){const r=records.get(old.module);c("original-preserved:"+old.module,r&&r.classification==="CURRENT33_RETAINED_ORIGINAL_UNCHANGED"&&eq(r.complete_original,old));}
 for(const old of readiness.subjects){const r=records.get(old.module);c("subject-preserved:"+old.module,r&&r.classification==="CURRENT33_SUBJECT_UNCHANGED"&&eq(r.source_record.source,old.pin)&&eq(r.imports,old.imports));}
 for(const x of sourceMap){const r=records.get(x.module);if(r?.source_record?.source.git_blob===x.pin.git_blob){const imports=[...texts[x.pin.git_blob].matchAll(/^import (\S+)$/gm)].map(x=>x[1]);c("whole-header:"+x.module,eq(imports,r.imports));}}
 for(const x of cl.excluded_aggregate_modules)c("excluded-aggregate:"+x.module,x.absent&&!records.has(x.module));
 c("exact-qualification-gap-count",cl.qualification_gaps.length===28);
 for(const x of cl.qualification_gaps)c("gap-not-adopted:"+x.module,x.record.adopted_as_original===false&&records.get(x.module)?.classification==="ADDITIONAL_UNACCEPTED_SOURCE_ONLY");
 c("prior-slice-peer-retained",cl.required_previous_slice.peer.git_blob==="76e87073177f62acb7d674a0c18abe2f160c3c58");
 return {schema:"p196-root-semantic5-import-review-v1",status:out.every(x=>x.pass)?"PASS_METADATA_ONLY":"FAILED",checks:out,scope:"Suffix549/union550 only; not the complete InitialNoResidual cone or a native acceptance",source_execution:0};
}