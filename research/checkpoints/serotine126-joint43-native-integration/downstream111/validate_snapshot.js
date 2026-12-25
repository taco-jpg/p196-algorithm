function validateDownstream111Snapshot(input, utilities, gitBlob) {
  const checks=[];
  const check=(name,condition,detail)=>{checks.push({name,pass:!!condition,detail:detail||null});};
  const pin=text=>{const bytes=utilities.utf8encode(text);return {bytes:bytes.length,sha256:utilities.sha256(bytes),git_blob_sha1:gitBlob(bytes,utilities)};};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const sourceFiles=input.files.filter(f=>f.role==="source");
  const reviewFiles=input.files.filter(f=>f.role==="review");
  check("exactly nine source/audit/review triples",sourceFiles.length===9&&reviewFiles.length===9&&input.files.filter(f=>f.role==="audit").length===9);
  for(const f of input.files){const p=pin(f.content);check("verbatim immutable identity: "+f.path,same(p,{bytes:f.origin.bytes,sha256:f.origin.sha256,git_blob_sha1:f.origin.git_blob_sha1}),f.origin);}
  for(const t of input.targets){
    const s=input.files.find(f=>f.key===t.key&&f.role==="source"),a=input.files.find(f=>f.key===t.key&&f.role==="audit"),rf=input.files.find(f=>f.key===t.key&&f.role==="review");
    const r=JSON.parse(rf.content);
    check("source/audit hashes remain review-bound: "+t.key,pin(s.content).sha256===r.source.sha256&&pin(a.content).sha256===r.audit.sha256);
    check("review retains source-only pass and no blockers: "+t.key,r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&Array.isArray(r.blockers)&&r.blockers.length===0);
    check("complete expanded audit byte equality: "+t.key,t.full_public_type===t.full_expanded_type&&r.full_expanded_audit_matches_public_type_byte_for_byte===true);
    const imports=[...s.content.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
    check("exact source imports: "+t.key,same(imports,t.imports)&&same(imports.filter(m=>m.startsWith("P196.")),input.graph.edges[t.module]));
    const eps=(r.endpoints||r.public_endpoints).map(e=>e.startsWith(r.module+".")?e:r.module+"."+e);
    check("original endpoint identity: "+t.key,r.module===t.module&&same(eps,t.endpoints)&&t.endpoints.length===1);
    const recorded=r.full_public_type||r.full_expanded_type;
    if(typeof recorded==="string")check("original full type convention preserved: "+t.key,recorded.trim()===t.full_public_type.trim());
    check("nine new targets remain native-pending: "+t.key,input.scope.targets[t.index-1].native_acceptance===false&&input.scope.targets[t.index-1].compiled_object===null);
  }
  const order=input.graph.project_order;
  const pos=new Map(order.map((m,i)=>[m,i]));
  check("exact project cardinality",order.length===58&&new Set(order).size===58&&input.graph.upstream_modules.length===49&&input.targets.length===9);
  for(const m of order)check("complete acyclic imports: "+m,Array.isArray(input.graph.edges[m])&&input.graph.edges[m].every(d=>pos.has(d)&&pos.get(d)<pos.get(m)));
  const targetNames=input.targets.map(t=>t.module);
  check("exact target order",same(targetNames,input.graph.new_modules)&&same(targetNames,input.scope.targets.map(t=>t.module)));
  check("fixed nine endpoints and twenty-seven stages",input.scope.new_module_count===9&&input.scope.new_endpoint_count===9&&input.scope.new_native_stage_count===27);
  check("no duplicated target/upstream module",input.graph.upstream_modules.every(m=>!targetNames.includes(m)));
  check("Joint43 is a new target",targetNames.includes("P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnJointRefinement"));
  check("finite111 remains an old accepted module",input.graph.upstream_modules.includes("P196.Actual196NongrowthAdjacency.OuterElevenNineJointTupleSets"));
  for(const u of input.upstream){
    check("upstream record and graph agree: "+u.module,input.graph.upstream_modules.includes(u.module)&&same(u.imports,input.graph.edges[u.module]));
    if(u.custody_bound===false)check("pending custody stays explicit: "+u.module,u.byte_intake_descriptor==null&&u.original_archive_intake==null);
    if(u.custody_bound===false&&(u.native_acceptance===false||u.native_acceptance===null))check("no invented accepted object: "+u.module,u.object==null&&u.accepted_module_receipt==null);
  }
  const tw=input.upstream.find(u=>u.module.endsWith(".OuterElevenNineSixthColumnTwoSixPhysical"));
  check("original TwoSix accepted once, custody pending",tw.native_acceptance===true&&tw.custody_bound===false&&tw.original_run.run_id===51753397652&&tw.observed_object.sha256==="05cc4aaaf00be2a691bd08bde16ec64913cdca3ab940428142071d86f63ee0ff");
  const classifier=input.upstream.find(u=>u.module.endsWith(".OuterElevenNineFourthColumnClassifier"));
  check("new classifier acceptance is upstream only",classifier.native_acceptance===true&&!targetNames.includes(classifier.module)&&classifier.original_run.run_id===51800149642&&classifier.object.sha256==="c6bbc60256eb5bf73ecfac8b7a03e2d5491327a26f0d891de1c3ddb7688097bd");
  for(const key of ["q4","q9","raw3future","raw3incoming","raw3six","final2FourEight","final2Small45","finite"]){
    const f=input.files.find(f=>f.role==="original-descriptor"&&f.key===key),d=JSON.parse(f.content);
    check("genuine original descriptor retained: "+key,(d.status==="ORIGINAL_STANDALONE_MODULE_INTAKE_VERIFIED"||d.status==="ORIGINAL_STANDALONE_MODULE_BYTES_VERIFIED")&&d.trace===null&&d.canonical_replay_key===null);
    check("original ZIP format retained: "+key,d.archive?.format==="zip");
  }
  check("source snapshot is concrete",/^[0-9a-f]{40}$/.test(input.scope.source_snapshot_commit));
  check("no activator/control approval inferred",input.scope.activation_base===null&&input.scope.activation_head===null&&input.scope.root_control_review===null&&input.scope.controller===null&&input.scope.workflow===null&&input.scope.activation_allowed===false);
  check("no proof or payload actions",input.scope.new_native_calls===0&&input.scope.old_builds===0&&input.scope.old_replays===0&&input.scope.artifact_payload_downloads===0&&input.scope.original_byte_validators_invoked===0&&input.scope.root_owned_ref_changes===0);
  check("existing bounds retained as future policy",input.scope.native_policy_to_inherit.cpus===1&&input.scope.native_policy_to_inherit.memory_gib===8&&input.scope.native_policy_to_inherit.aggregate_native_seconds===1200);
  return {schema:"p196-downstream111-author-source-binding-validation-v1",status:checks.every(c=>c.pass)?"STATIC_BINDING_PASS_NATIVE_BLOCKED":"STATIC_BINDING_FAILED",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,mathematical_reproofs:0,native_calls:0,original_intake_validator_calls:0,payload_downloads:0};
}
