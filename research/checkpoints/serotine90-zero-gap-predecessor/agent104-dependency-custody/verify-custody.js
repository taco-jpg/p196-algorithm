function verifyAgent104Custody(I) {
  "use strict";
  const checks = [], ck = (name, ok) => { if (!ok) throw Error(name); checks.push({name,status:"PASS"}); };
  const eq = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const U = Function(I.byte_utility.source+";return P196RawDataBytes;")();
  const id = s => U.rawIdentity(U.utf8Encode(s));
  ck("exact reviewed byte utility",id(I.byte_utility.source).computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  const D = new Map();
  for (const d of I.documents) { ck("unique role "+d.role,!D.has(d.role)); const x=id(d.text); ck("complete identity "+d.role,x.bytes===d.bytes&&x.sha256===d.sha256&&x.computed_git_blob===d.git_blob); D.set(d.role,d); }
  const d = r => { if(!D.has(r))throw Error("missing "+r); return D.get(r); }, p=r=>JSON.parse(d(r).text);
  const m=I.manifest, a=p("same_api"),b=p("101_api"),ta=p("same_types"),tb=p("101_types"),g=p("dag"),sg=p("same_dag");
  const targets=[...p("same_index").selected_sources,...p("101_index").selected_sources], norm=s=>s.replace(/\s+/g," ").trim();
  ck("six target rows",m.targets.length===6);
  for(let i=0;i<6;i++) {
    const t=m.targets[i],o=targets[i];
    ck("literal selected fields "+t.module,Object.entries(o).every(([k,v])=>eq(t[k],v)));
    ck("source identity "+t.module,d("source:"+t.module).git_blob===t.source_git_blob&&d("source:"+t.module).bytes===t.source_bytes);
    ck("audit identity "+t.module,d("audit:"+t.module).git_blob===t.audit_git_blob&&d("audit:"+t.module).bytes===t.audit_bytes);
    ck("target pending "+t.module,t.runtime_key===null&&t.products===null&&t.native_status==="PENDING");
  }
  ck("eleven literal endpoints",eq(m.endpoints,[...a.endpoints,...b.endpoints])&&m.endpoints.length===11);
  for(const e of m.endpoints) {
    const mod=e.physical_module??e.module,src=d("source:"+mod).text,aud=d("audit:"+mod).text,args=e.explicit_arguments??e.arguments;
    ck("complete header "+e.declaration,src.includes(e.header)&&/^\s*:=\s*by\b/.test(src.slice(src.indexOf(e.header)+e.header.length)));
    ck("arity "+e.declaration,args.length===e.argument_count);
    ck("full example "+e.declaration,norm(aud).includes(norm(e.header.replace(/^theorem\s+\S+/,"example")+" := by")));
    ck("full application "+e.declaration,norm(aud).includes(norm("exact "+e.declaration+" "+args.join(" "))));
    ck("axiom command "+e.declaration,aud.includes("#print axioms "+e.declaration));
    const t=(e.physical_module?ta:tb).endpoints.find(x=>x.declaration===e.declaration);
    ck("public type "+e.declaration,!!t&&t.header===e.header&&t.argument_count===e.argument_count&&eq(t.result,e.result));
  }
  ck("scopes4/28 and7/61",a.endpoints.length===4&&a.endpoints.reduce((n,e)=>n+e.argument_count,0)===28&&b.endpoints.length===7&&b.endpoints.reduce((n,e)=>n+e.argument_count,0)===61);
  ck("combined11/89",m.endpoints.reduce((n,e)=>n+e.argument_count,0)===89);
  ck("literal support definitions",eq(m.support_definitions,{same104189:a.support_definitions,exclusion10131418:b.support_definitions}));
  for(const [group,defs]of Object.entries(m.support_definitions))for(const [name,body]of Object.entries(defs))ck("support "+group+"."+name,m.targets.some(t=>d("source:"+t.module).text.includes(body)));
  ck("nineteen nodes",g.nodes.length===19&&m.source_nodes.length===19&&eq(g.topological_order,m.topological_order));
  const names=new Set(m.source_nodes.map(n=>n.module)),seen=new Set(["Std"]);let edges=0;
  for(const mod of m.topological_order) {
    const n=m.source_nodes.find(x=>x.module===mod),o=g.nodes.find(x=>x.module===mod),s=d("source:"+mod);
    ck("node literal "+mod,n.git_blob===o.git_blob&&n.bytes===o.bytes&&n.canonical_path===o.canonical_path&&eq(n.imports,o.imports));
    const imports=[...s.text.matchAll(/^import\s+([^\r\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));
    ck("source imports "+mod,eq(imports,n.imports));ck("topological order "+mod,imports.every(x=>seen.has(x)));
    ck("source row hashes "+mod,s.git_blob===n.git_blob&&s.bytes===n.bytes&&s.sha256===n.sha256);
    edges+=imports.filter(x=>names.has(x)).length;seen.add(mod);
  }
  ck("twenty-five internal edges",edges===25);
  ck("SAME graph subset",sg.nodes.every(n=>m.source_nodes.some(x=>x.module===n.module&&x.git_blob===n.git_blob&&eq(x.imports,n.imports))));
  const A=p("a6_report"),K=p("older_k7_report"),R=p("original239_report"),O=p("original95"),C=p("a6_dependency_rows"),P=p("historical_parent_manifest");
  ck("A6 raw SHA",d("a6_report").sha256==="b0d7eb17c7a4ec0ab2b81cf290c934ccad78d5034703c3799f5c6962500c7b81");
  ck("A6 success",A.status==="passed"&&A.errors.length===0&&A.phases.kernel_replay.status==="passed");
  ck("A6 actual15+1 scope",A.phases.kernel_replay.requested_replay_count===15&&A.phases.kernel_replay.accepted_unchanged_count===1&&A.phases.kernel_replay.module_count===16);
  ck("exact Lean4.19 compiler",A.toolchain==="leanprover/lean4:v4.19.0"&&A.compiler_version==="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)"&&K.compiler_version===A.compiler_version&&R.compiler_version===A.compiler_version);
  ck("K7 raw345 replay",K.status==="passed"&&K.phases.kernel_replay.status==="passed"&&K.phases.kernel_replay.requested_replay_count===345&&K.phases.kernel_replay.module_count===345&&K.phases.kernel_replay.accepted_unchanged_count===0&&K.errors.length===0);
  ck("K7 source commit remains empty",K.source_commit===""&&m.older_replay.source_commit==="");
  function rows(v,mod,out=[]){if(v&&typeof v==="object"){if(v.module===mod)out.push(v);for(const x of Object.values(v))if(x&&typeof x==="object")rows(x,mod,out);}return out;}
  const receipt=p("a6_identity");
  for(const n of m.agent104_dependencies){
    const x=C.records.find(x=>x.module===n.module),o=O.accepted_inputs[n.module].accepted_row;
    ck("A6 source/object/trace "+n.module,x.kernel_key===n.original_a6_key&&x.source_sha256===n.sha256&&eq(x.files,n.recorded_files));
    ck("three recorded files "+n.module,x.files.length===3&&[".lean",".olean",".trace"].every(e=>x.files.some(f=>f.path.endsWith(e))));
    ck("original95 exact binding "+n.module,o.accepted_kernel_key_provenance===x.kernel_key&&o.source_sha256===x.source_sha256&&o.object_sha256===x.object_sha256&&o.object_bytes===x.files.find(f=>f.path.endsWith(".olean")).bytes);
    ck("original A6 provenance "+n.module,eq(n.original_a6_provenance,o.provenance)&&o.provenance.original.ledger_sha256==="5bfeef6ca0a1637578a6caf939224301fd450e5e626313f63ac3121ccde78d09");
    ck("identity receipt agreement "+n.module,rows(receipt,n.module).some(r=>r.kernel_key===x.kernel_key&&r.source_sha256===x.source_sha256&&r.object_sha256===x.object_sha256));
    ck("A6 trio not newly replayed "+n.module,A.source_modules_sha256[n.module]===x.source_sha256&&!A.requested_build_modules.includes(n.module)&&!Object.hasOwn(A.phases.kernel_replay.accepted_module_keys,n.module));
    ck("olderK7 distinct key "+n.module,K.source_modules_sha256[n.module]===x.source_sha256&&K.phases.kernel_replay.accepted_module_keys[n.module]===n.older_independent_replay.key&&n.older_independent_replay.key!==x.kernel_key);
    ck("239 source presence is not acceptance "+n.module,R.source_modules_sha256[n.module]===x.source_sha256&&!Object.hasOwn(R.phases.kernel_replay.accepted_module_keys,n.module));
    ck("current binary custody unresolved "+n.module,n.current_binary_carrier_locator===null&&n.current_original_ledger_locator===null&&n.current_lake_companion_set===null);
  }
  ck("239 exact success18",R.status==="passed"&&R.phases.kernel_replay.module_count===18&&R.phases.kernel_replay.requested_replay_count===18&&R.errors.length===0);
  let direct=0,old=0;
  for(const n of m.existing_dependencies){
    ck("239 source agreement "+n.module,R.source_modules_sha256[n.module]===n.sha256);
    const key=R.phases.kernel_replay.accepted_module_keys[n.module];
    if(key){direct++;ck("239 direct key "+n.module,key===n.accepted_key&&n.authority==="ORIGINAL239_RAW_KERNEL_REPLAY");}
    else{old++;ck("inherited key "+n.module,P.accepted_dependencies[n.module]===n.accepted_key&&n.authority==="HISTORICAL_ACCEPTED_DEPENDENCY_FROM_FROZEN_PARENT_MANIFEST");}
    ck("no current intake "+n.module,n.current_product_intake===null);
  }
  ck("ten old dependencies seven direct plus three inherited",m.existing_dependencies.length===10&&direct===7&&old===3);
  const f=C.records.find(r=>r.module==="P196.Foundations.LychrelDigitSums");
  ck("A6/current Foundation equality",f.kernel_key===P.accepted_dependencies[f.module]&&f.source_sha256===d("source:"+f.module).sha256);
  ck("reused87 recorded hashes",m.recorded_carrier.sha256===O.existing_carriers.reused87.sha256&&m.recorded_carrier.manifest_sha256===O.existing_carriers.reused87.manifest_sha256&&m.recorded_carrier.recorded_bytes===O.carrier_current_byte_checks.reused87.bytes);
  ck("no current carrier claim",m.recorded_carrier.current_location_verified===false&&m.recorded_carrier.immutable_git_binary===null&&m.recorded_carrier.library_member_locator===null);
  ck("Library member existence unasserted",m.library_metadata_leads.every(x=>x.current_metadata_confirmed===true&&x.contains_required_product_carrier===null));
  ck("R134 source-only",p("r134_peer").status==="SOURCE_API_PASS_NATIVE_PENDING"&&p("r134_peer").native_acceptance===false&&m.additional_r134.accepted_key===null&&m.additional_r134.object_carrier===null&&m.additional_r134.included_in_current_six===false);
  ck("both source peers complete",p("same_peer").status==="PASS_SOURCE_ONLY_NATIVE_PENDING"&&p("101_peer").status==="INDEPENDENT56_PASS_SOURCE_ONLY_NATIVE_PENDING");
  for(const k of ["base_commit","run_id","job_id","attempt","carrier","ledger","accepted_module_keys"])ck("NULL runtime "+k,m.current_runtime[k]===null);
  for(const k of ["proof_builds","kernel_replays","provider_acquisitions","ref_mutations"])ck("zero "+k,m.current_runtime[k]===0);
  ck("qualified status",m.status==="SOURCE_INPUTS_FROZEN_PRODUCT_CUSTODY_UNRESOLVED"&&m.current_runtime.restoration_performed===false);
  const S=p("owner82_new_scope");
  ck("new scope83 metadata only",Object.keys(S.accepted_imports).length===83);
  for(const n of m.agent104_dependencies){const r=Object.values(S.accepted_imports).find(x=>x.module===n.module);ck("owner82 matching metadata "+n.module,r.source_sha256===n.sha256&&r.accepted_kernel_key_provenance===n.original_a6_key&&r.object_sha256===n.recorded_files.find(f=>f.path.endsWith(".olean")).sha256);}
  ck("owner82 referral retains current uncertainty",m.current_owner_route.existing83_custody_owner===257&&m.current_owner_route.trio_current_bytes_authenticated_here===false&&m.owner_requests.find(x=>x.agent===82).response_event===9428);
  return {schema:"p196-agent104-custody-verification-v1",status:"PASS_SOURCE_METADATA_AND_INTERFACES_ONLY",checks_passed:checks.length,checks_failed:0,scope:m.scope,checks,source_or_audit_edits:0,original_binary_acquisitions:0,proof_executions:0,current_runtime_ready:false};
}
