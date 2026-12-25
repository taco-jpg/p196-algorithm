function validatePacket(files, H, inspect, core) {
  const m=JSON.parse(files["manifest.json"]), r=JSON.parse(files["registry.json"]);
  const checks=[];
  function check(name,p){checks.push({name,passed:!!p});if(!p)throw Error(name);}
  check("two_modules",m.modules.length===2);
  check("three_endpoints",m.modules.flatMap(x=>x.endpoints).length===3);
  check("outside_completion30",m.outside_completion30===true);
  const sources=[];
  for(const row of m.modules){
    const s=files[row.source_path],x=inspect(s);
    check(row.module+"_source_hash",H.sha256(s)===row.source_sha256);
    check(row.module+"_source_bytes",H.utf8(s).length===row.source_utf8_bytes);
    check(row.module+"_imports",JSON.stringify(x.imports)===JSON.stringify(row.imports));
    check(row.module+"_audit_names",JSON.stringify(x.audits)===JSON.stringify(row.endpoints));
    check(row.module+"_audit_declarations",row.endpoints.every(e=>x.declarations[e]));
    sources.push({module:row.module,imports:x.imports,declared_endpoints:
      Object.fromEntries(row.endpoints.map(e=>[e,x.declarations[e]]))});
  }
  check("registry_endpoint_order",JSON.stringify(r.endpoints)===JSON.stringify(m.modules.flatMap(x=>x.endpoints)));
  const b=JSON.parse(files["dependency_bindings.json"]);
  for(const row of b.accepted_source_object_tuples){
    const exact=core.pairs.find(x=>x.module===row.module);
    check(row.module+"_accepted_tuple",!!exact&&exact.source_sha256===row.source_sha256&&
      exact.object_sha256===row.object_sha256&&JSON.stringify(exact.imports)===JSON.stringify(row.imports));
    check(row.module+"_snapshot_hash",H.sha256(files[row.snapshot])===row.source_sha256);
  }
  for(const row of m.pending_direct_dependencies)
    check(row.module+"_not_accepted",!core.pairs.some(x=>x.module===row.module));
  for(const key of ["compiler_calls","checker_calls","numeric_queries","intake_calls","accepted_proof_reruns"])
    check(key+"_zero",m[key]===0);
  return{schema:"p196-source-text-metadata-validation/v1",
    status:"PASS_TEXT_METADATA_ONLY_NOT_LEAN_EXECUTION",checks,sources,
    proof_execution:false,numerical_enumeration:false};
}
