function projectNativeCone(graph, originalBasis, subject, forwardProposal, approval, publication) {
  const samePin = (a,b) => a.git_blob===b.git_blob && a.bytes===b.bytes && a.sha256===b.sha256;
  const map = new Map(graph.records.map(r => [r.module,r]));
  map.set(subject.module, {
    module:subject.module,source:subject.source,
    imports:subject.imports.map(r=>r.module),prints:subject.printed_declarations,
    qualification:"NEW_SOURCE_NOT_INVOKED",basis:"13_HEAD_AUTHOR_PACKET",
    original_reuse_module:null
  });
  const old = new Map(originalBasis.records.map(r=>[r.module,r]));
  const state=new Map(),order=[],external=new Set();
  function visit(module) {
    if(module==="Std" || module.startsWith("Lean.")){external.add(module);return;}
    if(state.get(module)===2)return;
    if(state.get(module)===1)throw Error("Import cycle: "+module);
    const row=map.get(module);if(!row)throw Error("Missing import: "+module);
    state.set(module,1);row.imports.forEach(visit);state.set(module,2);order.push(module);
  }
  visit(subject.module);
  const official=forwardProposal.current_official_original_row;
  const historical=old.get(official.module);
  if(!historical || !samePin(historical.source,official.source) ||
     !samePin(historical.record.object,official.object))throw Error("Forward identity mismatch");
  if(approval.status!=="RELEASED_EXACT_CUSTODY_PUBLICATION_AND_IDENTICAL_OBJECT_PROVENANCE" ||
     publication.status!=="PUBLISHED_EXACT_REFERENCE" ||
     publication.commit!==official.transport.retained_commit)throw Error("Unreleased official binding");
  const records=order.map(module=>({...map.get(module),
    disposition:old.has(module)?"RETAINED_ORIGINAL_IMPORT_ONLY":"PENDING_NEW_SOURCE"}));
  const originals=order.filter(module=>old.has(module)).map(module=>{
    const r=old.get(module);
    if(module!==official.module)return r;
    return {...r,record:official,qualification:official.qualification,
      historical_original_record:r,
      raw_gate:"BOUNDED_OFFICIAL_GZIP_DECODE_AND_COMPLETE_RAW_IDENTITY_REQUIRED_BEFORE_INSTALL",
      new_source_compile_requested:false,
      current_binding_rule:"Root-approved exact source/object production binding; historical row retained, all other qualifiers unchanged."};
  });
  const subjects=records.filter(r=>r.disposition==="PENDING_NEW_SOURCE");
  return {root:subject.module,order,external:[...external].sort(),records,originals,subjects,
    counts:{total_modules:records.length,originals:originals.length,
      foundation_originals:originals.filter(r=>r.qualification==="EXISTING_ACCEPTED191_ORIGINAL_IMPORT_ONLY").length,
      other_originals:originals.filter(r=>r.qualification!=="EXISTING_ACCEPTED191_ORIGINAL_IMPORT_ONLY").length,
      pending_subjects:subjects.length,prints:subjects.reduce((n,r)=>n+(r.prints||[]).length,0)},
    missing:[],
    unadopted_native195_intersection:graph.qualifications.native195_successful_processes_not_adopted_as_originals.filter(n=>state.has(n))
  };
}
