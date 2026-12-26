function reproduceNative15Proposal(proposal,options={}) {
  const body=Object.fromEntries(Object.entries(proposal.files).map(([path,entry])=>[path,entry.content]));
  const H=new Function(body["reproduction/hash.js"]+"\n"+body["reproduction/git_tree.js"]+";return {utf8,sha256,sha1,gitBlob,pinText,computeGitTrees};")();
  const checks=[],P=raw=>H.pinText(raw),J=x=>JSON.stringify(x),S=x=>JSON.stringify(x,null,2)+"\n";
  const ok=(v,m)=>{if(!v)throw Error(m);checks.push(m);};
  const eq=(a,b,m)=>ok(J(a)===J(b),m);
  const pins={};
  for(const[path,entry]of Object.entries(proposal.files)){
    pins[path]=P(entry.content);
    eq(pins[path],{bytes:entry.bytes,sha256:entry.sha256,git_blob:entry.git_blob},"Complete proposal payload pin: "+path);
  }
  const trees=H.computeGitTrees(pins);
  ok(trees.root===proposal.computed_payload_tree,"Exact complete payload tree");
  eq(trees.trees,proposal.computed_trees,"All exact payload directory trees");
  const retention=JSON.parse(body["BASELINE_RETENTION.json"]),base={};
  for(const item of retention.files){base[item.original_path]=body[item.current_path];eq(P(base[item.original_path]),item.pin,"Exact retained baseline body: "+item.original_path);}
  const facts=JSON.parse(body["BUILD_FACTS.json"]),input=JSON.parse(body["input.json"]);
  const sourceSpec=JSON.parse(body["SOURCE_AUTHORITIES.json"]),oldSpec=JSON.parse(body["ACCEPTED_CONTEXTS.json"]);
  const sourcePayload={};
  for(const item of sourceSpec.modules){for(const path of[...item.reviews.map(r=>r.file),item.packet_file,item.source_file,item.audit_file,item.metadata_file])sourcePayload[path]=body[path];}
  sourcePayload["SOURCE_AUTHORITIES.json"]=body["SOURCE_AUTHORITIES.json"];
  const sourceBinding={spec:sourceSpec,raw:body["SOURCE_AUTHORITIES.json"],pin:P(body["SOURCE_AUTHORITIES.json"]),rows:sourceSpec.modules.map(x=>x.canonical_row),source_origins:input.source_origins,payload:sourcePayload};
  const oldBinding={object:oldSpec,raw:body["ACCEPTED_CONTEXTS.json"],pin:P(body["ACCEPTED_CONTEXTS.json"])};
  const oldRaw=Object.fromEntries(Object.keys(oldSpec.evidence).map(path=>[path,body[path]]));
  const oldSources=Object.fromEntries(JSON.parse(body["ACCEPTED_SOURCE_CONTEXT_MAP.json"]).files.map(item=>[item.module,{raw:body[item.path],pin:item.pin}]));
  function parts(s){const a=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)];return{header:s.slice(0,a[0].index),functions:Object.fromEntries(a.map((m,i)=>[m[1],s.slice(m.index,a[i+1]?.index??s.length)]))};}
  const build=new Function(body["reproduction/build_controls.js"]+";return buildNative15Controls;")();
  const built=build(H,base,parts(base["eight_six_incoming_gate.py"]),parts(base["prepare_eight_six.py"]),facts,sourceBinding,oldBinding,body["source_authority_binding.py"],body["accepted_context_binding.py"],body["reproduction/prepare_main.py.txt"],body["reproduction/driver_binding_block.py.txt"]);
  for(const[path,raw]of Object.entries(built.files))ok(raw===body[path],"Exact rebuilt current control/source member: "+path);
  const reviewPaths=["validation/original_contexts.js","validation/original_contexts_report.json","validation/source_authorities.js","validation/source_authorities_report.json","validation/supplier_map_v6.json","validation/original_text_recovery_manifest.json","reproduction/hash.js","reproduction/git_tree.js","reproduction/build_source_bindings.js","reproduction/build_controls.js","reproduction/assemble_payload.js","reproduction/simulate_preparation.js"];
  const assemble=new Function(body["reproduction/assemble_payload.js"]+";return assembleNative15Payload;")();
  const assembled=assemble(H,base,built,oldRaw,oldSources,sourceSpec,oldSpec,{exporter:body["export_console_evidence.py"],workflow_template:body["workflow.template.yml"],review_files:Object.fromEntries(reviewPaths.map(p=>[p,body[p]]))});
  for(const[path,raw]of Object.entries(assembled.files))ok(raw===body[path],"Exact rebuilt original/source/base custody member: "+path);
  const sourceCheck=new Function(body["validation/source_authorities.js"]+";return verifyNative15SourceBindings;")();
  const sourceReport=sourceCheck(H,sourceSpec,assembled.files,sourceSpec.module_order);
  ok(S(sourceReport)===body["validation/source_authorities_report.json"],"Exact631 source-authority program reproduction");
  const oldReportRaw=body["validation/original_contexts_report.json"];
  let originalReexecuted=false;
  if(options.revalidate_original_text===true){
    const originalCheck=new Function(body["validation/original_contexts.js"]+";return verifyAcceptedContexts;")();
    const rawSources=Object.fromEntries(Object.entries(oldSources).map(([k,v])=>[k,v.raw]));
    const report=originalCheck(oldSpec,oldRaw,rawSources,s=>P(s).sha256,P);
    ok(S(report)===oldReportRaw,"Exact1652 original-context program reproduction");
    originalReexecuted=true;
  }
  const simulate=new Function(body["reproduction/simulate_preparation.js"]+";return simulateNative15Preparation;")();
  const simulation=simulate(H,assembled.files,built.input,oldSpec,sourceSpec,oldReportRaw,sourceReport);
  ok(simulation.raw===body["PREPARED_CONTROL.json"],"Byte-exact prepared control reconstruction");
  eq(simulation.pin,proposal.expected_prepared_control,"Exact expected prepared control pin");
  const allowlist=JSON.parse(body["CONSOLE_ALLOWLIST.json"]);
  const verify=new Function(body["AUTHOR_CHECKS.js"]+";return verifyNative15Controller;")();
  const author=verify(H,assembled,built,base,facts,sourceBinding,oldBinding,oldSources,simulation,allowlist,oldReportRaw,body["validation/source_authorities_report.json"]);
  ok(S(author)===body["AUTHOR_CHECKS.json"],"Byte-exact1980 controller-author report reproduction");
  const manifest=JSON.parse(body["payload_manifest.json"]),expected={};
  for(const path of Object.keys(body).filter(p=>p!=="payload_manifest.json").sort())expected[path]=pins[path];
  eq(manifest.files,expected,"Exact strict complete payload manifest");
  eq(P(body["payload_manifest.json"]),proposal.manifest,"Exact manifest identity");
  const rendered=body["workflow.template.yml"].replace("__PAYLOAD_MANIFEST_SHA256__",proposal.manifest.sha256).replaceAll("__PREPARED_CONTROL_SHA256__",simulation.pin.sha256);
  ok(rendered===proposal.workflow.content,"Exact installed-workflow proposal rendering");
  return {schema:"p196-r91-native15-complete-proposal-reproduction-v1",status:"PASS_EXACT_TEXT_DATA_CONTROL_REPRODUCTION",
    checks:checks.length,source_authority_checks:sourceReport.check_count,controller_author_checks:author.check_count,
    original_context_report_pin:P(oldReportRaw),original_context_reexecuted:originalReexecuted,
    original_context_checks:1652,payload_files:Object.keys(body).length,payload_tree:trees.root,
    prepared_control:simulation.pin,workflow:P(rendered),
    native_processes:0,Python_executed:false,provider_original_acquisitions:0,ref_mutations:0};
}
