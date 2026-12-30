function projectAuthoredSuffix(I) {
  const checks=[],ck=(name,pass)=>{checks.push({name,pass});if(!pass)throw Error(name);};
  const copy=x=>JSON.parse(JSON.stringify(x));
  const graph=copy(I.graph);
  const imports=t=>[...t.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
  for(const r of I.authored)graph[r.module]=imports(r.text);
  function walk(roots){
    const done=new Set(),active=new Set(),order=[],missing=new Set();
    function visit(m){
      if(m==="Std"||m.startsWith("Init.")||m.startsWith("Lean."))return;
      if(active.has(m))throw Error("import cycle "+m);
      if(done.has(m))return;
      if(!graph[m]){missing.add(m);return;}
      active.add(m);for(const d of graph[m])visit(d);
      active.delete(m);done.add(m);order.push(m);
    }
    for(const r of roots)visit(r);
    return{roots,nodes:[...done].sort(),missing:[...missing].sort(),order};
  }
  const suffix=walk([I.suffix_root]),combined=walk([I.suffix_root,...I.current33_modules]);
  const previous=new Map(I.prior_records.map(r=>[r.module,r]));
  const originals=new Set(I.prior_records.filter(r=>r.classification==="CURRENT33_RETAINED_ORIGINAL_UNCHANGED").map(r=>r.module));
  const subjects=new Set(I.current33_modules),authored=new Map(I.authored.map(r=>[r.module,r]));
  const rows=combined.nodes.map(module=>{
    const r=previous.get(module),a=authored.get(module);
    if(a){
      return{module,classification:"ADDITIONAL_UNACCEPTED_SOURCE_ONLY",imports:graph[module],
        source_record:{module,source:a.pin,current_status:"SOURCE_ONLY_NOT_INVOKED",current_accepted_original_binding:false,
          prior_source:r?.source_record?.source??null,imports:graph[module],
          source_change:a.kind,authored_in_this_packet:true},
        retained_prior_record:r??null,native195_qualification_gap:r?.native195_qualification_gap??null,
        conditional_import_override:null};
    }
    ck("closure.retained.record."+module,!!r);
    ck("closure.retained.imports."+module,JSON.stringify(r.imports)===JSON.stringify(graph[module]));
    return copy(r);
  });
  for(const r of rows.filter(r=>r.classification==="CURRENT33_RETAINED_ORIGINAL_UNCHANGED"||r.classification==="CURRENT33_SUBJECT_UNCHANGED"))
    ck("current33.record.unchanged."+r.module,JSON.stringify(r)===JSON.stringify(previous.get(r.module)));
  const count=w=>({modules:w.nodes.length,originals:w.nodes.filter(m=>originals.has(m)).length,current33:w.nodes.filter(m=>subjects.has(m)).length,additional:w.nodes.filter(m=>!originals.has(m)&&!subjects.has(m)).length,missing:w.missing});
  const counts={suffix:count(suffix),combined:count(combined)};
  ck("count.suffix.549",counts.suffix.modules===549);
  ck("count.combined.550",counts.combined.modules===550);
  ck("count.originals.153",counts.combined.originals===153);
  ck("count.current33.33",counts.combined.current33===33);
  ck("count.additional.364",counts.combined.additional===364);
  ck("closure.complete",suffix.missing.length===0&&combined.missing.length===0);
  const excluded=I.excluded.map(module=>({module,absent:!suffix.nodes.includes(module)}));
  for(const r of excluded)ck("excluded."+r.module,r.absent);
  const gaps=rows.filter(r=>r.native195_qualification_gap).map(r=>({module:r.module,record:r.native195_qualification_gap}));
  ck("qualification.gaps.28",gaps.length===28);
  return{schema:"p196-authored-through36-suffix-import-projection-v1",
    status:"SOURCE_ONLY_COMPLETE_SUFFIX_IMPORTS_NOT_A_NATIVE_COHORT",
    suffix,combined,counts,records:rows,qualification_gaps:gaps,
    graph:Object.fromEntries(combined.nodes.map(m=>[m,graph[m]])),excluded_aggregate_modules:excluded,
    required_previous_slice:I.previous_slice,
    current33:I.current33_pin,checks,
    qualification:"This exact projection applies only to the authored phase36 suffix and its union with unchanged Native33. It does not project the entire new InitialNoResidual cone. The previous 11-source slice is required. No original object is adopted and no Native195 qualification gap is promoted.",
    subject_execution:false,finite_evaluation:false};
}
