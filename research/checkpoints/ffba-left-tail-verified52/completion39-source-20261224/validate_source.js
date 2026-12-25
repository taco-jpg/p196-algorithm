function validateSource39(files,api){
 const check=[],ok=(name,pass)=>{check.push({name,pass});if(!pass)throw Error(name);};
 const read=p=>JSON.parse(files[p]);const m=read("manifest.json"),reg=read("registry.json").Completion39,ep=read("endpoint_statements.json"),core=read("lineage/accepted514_core.json"),prior=read("history/original38_manifest.json"),gate=read("lineage/original38_gate.json"),acceptance=read("lineage/original38_acceptance.json");
 ok("accepted_core_pin",api.sha256(files["lineage/accepted514_core.json"])===m.accepted514_core_sha256);
 ok("accepted514",core.pairs.length===514&&acceptance.accepted_count===514&&acceptance.status==="PASS");
 ok("original38_partial_only",gate.new_objects_checked===5&&gate.endpoint_audits_checked===13&&acceptance.failed===3&&acceptance.blocked===33&&acceptance.whole_original_gate_passed===false);
 ok("scope",m.targets.length===41&&ep.length===94&&m.total_module_count===555);
 const known=new Set(core.pairs.map(r=>r.module)),priorMap=new Map(prior.targets.map(r=>[r.module,r])),oldGate=new Map(gate.targets.map(r=>[r.module,r]));
 const names=[],endpoints=[];let unchanged=0,failed=0,preventive=0,fresh=0;
 for(const r of m.targets){
  const s=files[r.source_path];ok(r.module+".source",typeof s==="string"&&api.sha256(s)===r.source_sha256&&api.utf8(s).length===r.source_utf8_bytes);
  ok(r.module+".paths",r.target_source_path===r.module.replaceAll(".","/")+".lean"&&r.source_path==="source_text/"+r.target_source_path+".txt");
  ok(r.module+".not_accepted",!known.has(r.module));
  const im=[...s.matchAll(/^import ([^\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));ok(r.module+".imports",JSON.stringify(im)===JSON.stringify(r.imports)&&im.every(d=>known.has(d)||m.external_toolchain_imports.includes(d)));
  ok(r.module+".no_admissions",!/(?<![A-Za-z_])(sorry|admit|axiom|unsafe|native_decide)(?![A-Za-z_])/.test(s));
  const rv=r.provenance.independent_review;ok(r.module+".review",!!rv&&api.sha256(files[rv.path])===rv.sha256&&read(rv.path).status.startsWith("PASS"));
  const p=priorMap.get(r.module),kind=r.provenance.kind;
  if(kind==="UNCHANGED38_BLOCKED_SOURCE"){unchanged++;ok(r.module+".prior_exact",p.source_sha256===r.source_sha256&&oldGate.get(r.module).status==="BLOCKED_MISSING_ACCEPTED_IMPORTS");}
  else if(kind==="ACTUAL38_FAILURE_PROOF_ONLY_REPAIR"){failed++;ok(r.module+".prior_failed",p.source_sha256===r.provenance.original_source_sha256&&oldGate.get(r.module).status==="FAILED_NOT_ACCEPTED");}
  else if(kind==="PREVENTIVE_PROOF_ONLY_REPAIR"){preventive++;ok(r.module+".prior_blocked",p.source_sha256===r.provenance.original_source_sha256&&oldGate.get(r.module).status==="BLOCKED_MISSING_ACCEPTED_IMPORTS");}
  else {fresh++;ok(r.module+".new",kind==="NEW_OUTSIDE38_SOURCE"&&!p);}
  for(const name of r.endpoints){const e=ep.find(x=>x.module===r.module&&x.name===name);ok(name+".statement",!!e&&e.source_sha256===r.source_sha256&&api.sha256(e.header)===e.header_sha256&&s.includes(e.header+" :="));}
  known.add(r.module);names.push(r.module);endpoints.push(...r.endpoints);
 }
 ok("exact_kinds",unchanged===32&&failed===3&&preventive===1&&fresh===5);
 ok("registry",JSON.stringify(names)===JSON.stringify(reg.modules)&&JSON.stringify(endpoints)===JSON.stringify(reg.endpoints)&&new Set(endpoints).size===94&&JSON.stringify(reg.endpoint_modules)===JSON.stringify(Object.fromEntries(m.targets.flatMap(r=>r.endpoints.map(e=>[e,r.module])))));
 const needed=new Set(m.targets.flatMap(r=>r.imports)),direct=core.pairs.filter(r=>needed.has(r.module));
 ok("direct14",direct.length===14&&JSON.stringify(direct)===JSON.stringify(m.accepted_direct_dependencies));
 ok("roots6",names.filter(n=>!needed.has(n)).length===6);
 ok("source_review_coverage",m.targets.every(r=>r.provenance.own_native_gate_status==="PENDING"));
 return {schema:"p196-completion39-source-data-validation/v1",status:"PASS",checks:check,passed:check.length,compiler_calls:0,checker_calls:0,accepted_proof_reruns:0};
}
