"use strict";
function verifyExactNineCompilationPackage(input) {
  const U = Function(input.utility.content + ";return P196RawDataBytes;")();
  const id = s => U.rawIdentity(U.utf8Encode(s, U.LIMITS.logical_record_bytes));
  const eq = (a,b) => U.equalLosslessValues(a,b);
  const checks = [];
  function check(name, condition) {
    checks.push({name, pass:condition === true});
    if (condition !== true) throw new Error("CHECK_FAILED: " + name);
  }
  function parse(s) { return JSON.parse(s); }
  function imports(s) { return Array.from(s.matchAll(/^import ([^\r\n]+)$/gm),m=>m[1]); }
  function caller(header) {
    const s=header.replace(/^theorem [A-Za-z0-9_]+/,"");
    const binders=[]; let depth=0,start=-1,stop=-1;
    for(let i=0;i<s.length;i++){
      const ch=s[i];
      if(ch==="("){ if(depth===0)start=i; depth++; }
      else if(ch===")"){ depth--; if(depth===0)binders.push(s.slice(start+1,i)); }
      else if(ch===":"&&depth===0){ stop=i; break; }
    }
    if(stop<0||depth!==0)throw Error("Malformed explicit caller");
    return binders.flatMap(b=>b.slice(0,b.indexOf(":")).trim().split(/\s+/));
  }
  function headerOf(source) {
    const names=Array.from(source.matchAll(/^theorem ([A-Za-z0-9_]+)/gm),m=>m[1]);
    if(names.length!==1)throw Error("Expected one public theorem");
    const start=source.indexOf("theorem "+names[0]);
    const end=source.indexOf(":=",start);
    return {name:names[0],header:source.slice(start,end),delimiter:source.slice(end,end+5)};
  }
  const R=input.records;
  for(const [name,record] of Object.entries(R)){
    const actual=id(record.content);
    check("raw record identity: "+name, actual.computed_git_blob===record.git_blob &&
      actual.computed_git_blob===record.computed_git_blob && actual.bytes===record.bytes && actual.sha256===record.sha256);
  }
  check("reviewed byte utility",id(input.utility.content).computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  const D=Object.fromEntries(Object.entries(input.documents).map(([k,v])=>[k,parse(v)]));
  const scope=D["CompilationScope.json"], interfaces=D["PublicInterfaces.json"], graph=D["SourceClosure.json"], extra=D["AdditionalAcceptedInput.json"];
  const targets=interfaces.targets;
  const expectedPins=[
    "6f88809f4c761d124fe950c89da05fae7a67d188","184faef08ac69a9995ccfd8463ed41f31edd6ed2",
    "3f2d1a5bcb983d41515878edcabbe8a6255d7e7d","d74b60f151829f8ce075ea309273dfcc72361f08",
    "6c9d1f31a4503fa309e3acdd3f5b0e1990d6cd1d"];
  const expectedAuditPins=[
    "02b232677a4c4de426dab155bfb10c95502ebb6f","1680e29d6bbec63152ee26b330af09ae0c9d221d",
    "b7cd65f46dd17a4d8668dc736ab6f0b23716e77d","fee09f442a309d373925cf69e6492431896a6f4c",
    "6d0905d11f4bc7eeb58b15493e45d90df02f134e"];
  const expectedArgs=[["v","q","V","Q","hv","hq","hvG","hWidth","hvq","hV","hv4","hLow5","hHigh5"],
    ["k","d","L","hd","hL","h0","h1","h2","h3","hHigh"],
    ["k","W","r","d","hk","hc","hW","hr","h0","h1","h2","h3"],
    ["k","d","W","hd","hW","h0","h1","h2","h3"],["k","d","W","hd","hW","h0","h1","h2","h3"]];
  check("five exact selected sources",eq(targets.map(t=>t.source.git_blob),expectedPins));
  check("five unchanged imported audit blobs",eq(targets.map(t=>t.audit.git_blob),expectedAuditPins));
  check("full arities 13/10/12/9/9 and total53",eq(targets.map(t=>t.explicit_argument_count),[13,10,12,9,9])&&
    targets.reduce((a,t)=>a+t.explicit_argument_count,0)===53);
  check("five fresh module and endpoint counts",scope.mathematical_scope.fresh_modules===5&&scope.mathematical_scope.full_endpoints===5&&
    scope.mathematical_scope.first_replays_required===5&&scope.mathematical_scope.full_imported_examples===5&&interfaces.full_endpoint_count===5);
  for(let i=0;i<targets.length;i++){
    const t=targets[i],s=R[t.source_record].content,a=R[t.audit_record].content,h=headerOf(s);
    check("full public header exact "+i,h.header===t.full_header&&h.delimiter===t.source_delimiter&&t.source_delimiter===":= by");
    check("full caller names measured "+i,eq(caller(h.header),expectedArgs[i])&&eq(t.full_arguments,expectedArgs[i]));
    const ai=a.indexOf("\nexample")+1,ae=a.indexOf(":=",ai),ah=a.slice(ai,ae);
    check("full unspecialized imported statement "+i,ah===t.full_example_header&&
      ah.trimEnd()===h.header.replace(/^theorem [A-Za-z0-9_]+/,"example").trimEnd());
    check("exact per-audit proof delimiter "+i,a.slice(ae).startsWith(t.audit_delimiter)&&
      t.audit_delimiter===(i===2?":=":":= by")&&(i!==2||!a.slice(ae).startsWith(":= by")));
    check("full explicit endpoint application "+i,a.includes(t.endpoint+"\n    "+expectedArgs[i].join(" ")));
    check("one audit example and named axiom command "+i,(a.match(/^example\b/gm)||[]).length===1&&
      a.includes("#print axioms "+t.endpoint));
    check("direct imports and original options exact "+i,eq(imports(s),t.imports)&&
      eq(s.split("\n").filter(x=>x.startsWith("set_option ")),t.options));
    check("unchanged checkpoint paths remain outside canonical build "+i,
      t.source_copy_path.startsWith(input.packet+"/sources/")&&t.source_copy_path.endsWith(".lean.txt")&&
      t.audit_copy_path===input.packet+"/audits/Audit"+i+".lean.txt"&&
      t.canonical_path==="lean/"+t.module.replaceAll(".","/")+".lean"&&
      !t.source_copy_path.startsWith("lean/")&&!t.audit_copy_path.startsWith("lean/"));
    check("source/audit identity map "+i,eq(id(s),{bytes:t.source.bytes,computed_git_blob:t.source.computed_git_blob,sha256:t.source.sha256})&&
      eq(id(a),{bytes:t.audit.bytes,computed_git_blob:t.audit.computed_git_blob,sha256:t.audit.sha256}));
    const metadata=parse(R[t.type_record||t.api_record].content);
    check("original public metadata exact "+i,t.type_record?metadata.full_header===t.full_header:
      metadata.raw_public_types[t.endpoint].trim()===t.full_header.slice(("theorem "+h.name).length).trim());
    check("new target authority remains null "+i,t.native.accepted===false&&
      ["source_commit","run","job","artifact","receipt","key"].every(k=>t.native[k]===null)&&
      t.proof_body_changed===false&&t.full_type_changed===false&&t.audit_changed===false);
  }
  check("R134 complete three-arm caller retained",targets[2].full_header.includes("(hr : r = 10 ∨ r = 9 ∨ r = 14)")&&
    targets[2].full_header.includes("(r = 10 ∧ z = 5 ∧ h = 0)")&&
    targets[2].full_header.includes("(r = 9 ∧ z = 4 ∧ h = 1)")&&
    targets[2].full_header.includes("(r = 14 ∧ z = 7 ∧ h = 0)"));
  check("21134 same-witness retained type metadata",parse(R.type21134.content).retained_facts===35&&parse(R.type21134.content).appended_facts===3);
  check("5279 same-witness retained type metadata",parse(R.type5279.content).retained_facts===16&&parse(R.type5279.content).appended_facts===3);
  const support=interfaces.referenced_public_support_definitions[0],ss=R.clock.content.indexOf("def TwoElevenIncomingClockProfile");
  const se=R.clock.content.indexOf("\nprivate theorem",ss);
  check("complete referenced clock predicate retained",support.definition===R.clock.content.slice(ss,se).trimEnd()&&
    eq(id(support.definition),support.definition_identity)&&support.copied_into_new_source===false);
  const sourcePeerRecords=[R.generic_nine_peer,R.consumer_peer,R.r134Peer,R.parent5279_peer,R.consumer_peer];
  for(let i=0;i<targets.length;i++){
    const p=parse(sourcePeerRecords[i].content),n=p.independent_checks||p.independent_check_count||p.checks_passed||p.mechanical_checks;
    check("existing full source peer binding "+i,sourcePeerRecords[i].git_blob===targets[i].source_peer.index&&
      n===targets[i].source_peer.checks&&sourcePeerRecords[i].content.includes(targets[i].source.git_blob));
  }
  const inv=parse(R.native5Inventory.content),ni=parse(R.native5Index.content);
  check("frozen retry5 authority pins",scope.frozen_retry5.index.git_blob==="cadc1a251dff68b9b588f2b891a36a303120de98"&&
    scope.frozen_retry5.publication_inventory.git_blob==="e5f522a95e60aae43367d52ecebb06d0cd74cc0a"&&
    scope.frozen_retry5.constants.git_blob==="ad24237a232410fb930bd6ab94f0c413e9032e15");
  check("retry5 full59 scope remains literal",eq(scope.frozen_retry5.original_scope_literal,inv.scope)&&
    inv.scope.explicit_arguments===59&&inv.scope.fresh_modules===5&&inv.scope.full_endpoints===5&&
    scope.frozen_retry5.changed===false&&interfaces.native5_prerequisites.changed===false);
  const pk=["generic_repair","actual_base","actual_high_cut","generic_fifth","actual_fifth"];
  const ak=["native5Audit13","native5Audit9","native5Audit10HighCut","native5Audit17","native5Audit10Fifth"];
  const ac=[13,9,10,17,10];
  for(let i=0;i<pk.length;i++){
    const s=R[pk[i]].content,a=R[ak[i]].content,h=headerOf(s);
    const ai=a.indexOf("\nexample")+1,ae=a.indexOf(":=",ai),ah=a.slice(ai,ae);
    check("retry5 source selection and audit unchanged "+i,scope.frozen_retry5.source_pins[i]===R[pk[i]].git_blob&&
      interfaces.native5_prerequisites.entries[i].source.git_blob===R[pk[i]].git_blob&&
      interfaces.native5_prerequisites.entries[i].audit.git_blob===R[ak[i]].git_blob&&
      inv.source_graph.some(n=>n.git_blob===R[pk[i]].git_blob));
    check("retry5 complete public/audit boundary "+i,h.header.replace(/^theorem [A-Za-z0-9_]+/,"example").trimEnd()===ah.trimEnd()&&
      caller(h.header).length===ac[i]);
  }
  check("retry5 current success not fabricated",scope.frozen_retry5.success_evidence_in_this_package===null&&
    ni.runtime_authority===undefined&&scope.runtime.ready===false);
  check("effective alias repair selected",graph.source_selection_delta.historical_source==="15e214da28e9a557f919cde2f104b6cb99f9d033"&&
    graph.source_selection_delta.selected_source==="679145c7099c9b240474804fc64104377522ada9"&&
    graph.source_selection_delta.repair_record===R.generic_repair_record.git_blob&&
    graph.source_selection_delta.source_peer===R.generic_repair_peer.git_blob&&
    graph.source_selection_delta.public_type_and_full13_audit_unchanged===true);
  const nodes=graph.nodes,map=new Map(nodes.map(n=>[n.module,n]));
  const recordByPin=new Map(Object.values(R).map(r=>[r.git_blob,r]));
  check("complete13 unique source nodes",nodes.length===13&&map.size===13&&graph.complete_module_count===13);
  check("source role partition3/5/5",nodes.filter(n=>n.role==="HISTORICALLY_ACCEPTED_INPUT").length===3&&
    nodes.filter(n=>n.role==="FROZEN_NATIVE5_PREREQUISITE").length===5&&nodes.filter(n=>n.role==="FRESH_NATIVE_TARGET").length===5);
  for(const n of nodes){
    const r=recordByPin.get(n.source.git_blob);
    check("DAG source/import exact "+n.module,!!r&&eq(imports(r.content),n.imports)&&
      n.path==="lean/"+n.module.replaceAll(".","/")+".lean"&&n.source.sha256===r.sha256);
    check("DAG topological prerequisites "+n.module,n.imports.every(m=>m==="Std"||(map.has(m)&&map.get(m).order<n.order)));
  }
  const seen=new Set();
  function visit(m){if(m==="Std"||seen.has(m))return;const n=map.get(m);if(!n)throw Error("Missing "+m);seen.add(m);n.imports.forEach(visit);}
  targets.forEach(t=>visit(t.module));
  check("all selected roots reach exactly13",seen.size===13&&nodes.every(n=>seen.has(n.module)));
  seen.clear();visit(targets[4].module);
  check("final exact5279 reaches full13 cone",seen.size===13&&nodes.every(n=>seen.has(n.module)));
  check("fresh target order topological and complete",eq(graph.fresh_build_order,targets.map(t=>t.module))&&
    eq(graph.topological_order,nodes.map(n=>n.module)));
  check("only Std outside source closure",nodes.every(n=>n.imports.every(m=>m==="Std"||map.has(m)))&&eq(graph.builtin_external_imports,["Std"]));
  check("no weaker a9e source dependency",nodes.every(n=>n.source.git_blob!=="a9e131c6d2b88d7a1c703caee9e5d7558d762dbe")&&
    graph.excluded_unneeded_source==="a9e131c6d2b88d7a1c703caee9e5d7558d762dbe");
  check("old failed15e not selected",nodes.every(n=>n.source.git_blob!=="15e214da28e9a557f919cde2f104b6cb99f9d033"));
  const accepted=nodes.filter(n=>n.role==="HISTORICALLY_ACCEPTED_INPUT").map(n=>n.module);
  const priorInputs=inv.compile_closure.filter(m=>Object.hasOwn(inv.retained_source_pins,m));
  const newAccepted=accepted.filter(m=>!priorInputs.includes(m));
  check("one additional accepted dependency",eq(newAccepted,["P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth"])&&
    extra.module===newAccepted[0]&&graph.only_additional_accepted_module_beyond_native5_compile_inputs===extra.module);
  check("native5 mathematical imports preserved",eq(graph.native5_compile_imports_literal,inv.compile_closure)&&priorInputs.length===2);
  const spec=parse(R.historical239_spec.content), owner=parse(R.fiveTwoOwner.content)[extra.owner.project];
  const rawImported=U.parseLosslessJSON(R.actual239Imported.content).value;
  const rawVerification=U.parseLosslessJSON(R.actual239Verification.content).value;
  check("accepted key preserved from saved authority",extra.accepted_historical_key===spec.all_parent_keys[extra.module]&&
    extra.accepted_historical_key==="41d57ce8255c39261f99f34ba46385c01299957dfe1880ed6883e6063a1ae020");
  check("accepted source exact25137",extra.source.git_blob==="25137efc804f29b5b1fdb1571764fd975dac8db3"&&
    extra.source.sha256===R.five_two_growing.sha256&&
    rawVerification.source_modules_sha256[extra.module]===R.five_two_growing.sha256);
  check("accepted owner path and historical pin",extra.owner.path==="lean/registry.d/serotine90_actual_incoming_prefix_exclusions.json"&&
    extra.owner.source.git_blob==="70433433d7f306f38dd5ef7f7725d09cbdb7dee2"&&
    spec.owner_pins[extra.owner.path]===extra.owner.source.git_blob);
  check("owner module root and full endpoint binding",owner.roots.includes(extra.module)&&owner.modules.includes(extra.module)&&
    owner.endpoints.includes(extra.endpoint)&&owner.endpoint_modules[extra.endpoint]===extra.module&&extra.owner.new_owner_written===false);
  check("exact accepted Foundation dependency",eq(imports(R.five_two_growing.content),["P196.Foundations.LychrelDigitSums"])&&
    extra.immediate_foundation.source.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&
    extra.immediate_foundation.accepted_historical_key===spec.all_parent_keys["P196.Foundations.LychrelDigitSums"]);
  check("original239 raw saved receipt identities",R.actual239Imported.git_blob==="f39eb381bcf1eb797dac5371f6213021b762a499"&&
    R.actual239Imported.bytes===354787&&R.actual239Verification.git_blob==="a30724860f17b056743485e02943c2986f4a894a"&&
    R.actual239Verification.bytes===838390);
  check("original239 source/run/toolchain bound",rawImported.source_commit===spec.source_commit&&
    rawVerification.source_commit===spec.source_commit&&spec.run_id===51936138021&&spec.job_id===160575988754&&
    rawVerification.toolchain==="leanprover/lean4:v4.19.0"&&
    rawVerification.compiler_version==="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)");
  check("original239 all saved statuses passed",rawVerification.status==="passed"&&
    Object.values(rawVerification.phases).every(p=>p.status==="passed")&&
    rawImported.status==="ALL_TWENTYNINE_FULL_IMPORTED_EXAMPLES_PASSED");
  check("accepted FiveTwoG reused without fresh239 replay",!rawVerification.requested_build_modules.includes(extra.module)&&
    !Object.hasOwn(rawVerification.phases.kernel_replay.accepted_module_keys,extra.module)&&
    rawVerification.phases.kernel_replay.requested_replay_count===18&&
    extra.historical239.this_module_in_original239_fresh_build_list===false&&
    extra.historical239.this_module_in_original239_fresh_replay_keys===false&&
    rawImported.accepted_input_compilations===0&&rawImported.kernel_replay_invocations===0);
  check("original239 genuine ledger hash preserved",eq(rawImported.ledger_before,rawImported.ledger_after)&&
    eq(extra.historical239.ledger_before,rawImported.ledger_before)&&rawImported.ledger_before.bytes===10148&&
    rawImported.ledger_before.sha256==="58b940bcd742fb434204e7056219ccaa1d7e52578c743601087868950c8e4dd3");
  check("future ledger membership not invented",extra.historical239.ledger_body_read_in_this_preparation===false&&
    extra.historical239.ledger_membership_in_future_input===null&&extra.future.ledger===null);
  const stem=extra.module.replaceAll(".","/");
  const paths=["lean/.lake/build/ir/"+stem+".c","lean/.lake/build/ir/"+stem+".c.hash",
    ...[".ilean",".ilean.hash",".olean",".olean.hash",".trace"].map(e=>"lean/.lake/build/lib/lean/"+stem+e)];
  check("seven actual product member paths",eq(extra.original239_products.map(x=>x.path),paths)&&extra.products_count===7);
  const sizes=[1309,20,8488,20,154608,19,818];
  const shas=["0508c7b5940e8f26d6aa5e93193096e357a87a20bd548035c7118064980d07da",
    "68a68a4181e4796af33ee51ea935d1189bb4758d52d319d2d835933402541569",
    "ece07be12e8e189094eff2bfb5e3eecf213ebe0474899eae3f3a5d2a6a5b5fd4",
    "fcd96a73d9e0ec5ff628baf54011d8076f2a63447a1fc998755274f6270af196",
    "430b123961e93ae5bf6d121b2db31f2037916ddeb1b6555ff4c8e57d1938d49b",
    "22b4a7c6b759ff03803ab186af892b06a0cf4ab1b4d42724d256902d4a435e10",
    "f4dd91220f88e514918a083fb36153c44e3ca8b77d49fe40fad68cbbc4d037dc"];
  for(let i=0;i<paths.length;i++){
    const p=extra.original239_products[i],b=rawImported.all441_product_fingerprints_before[p.path],a=rawImported.all441_product_fingerprints_after[p.path];
    check("extra product raw before/after equality "+i,eq(p.record_before,b)&&eq(p.record_after,a)&&eq(a,b));
    check("extra product exact size/hash "+i,b.bytes===sizes[i]&&b.size===sizes[i]&&b.sha256===shas[i]);
    check("unsafe ns tokens retained losslessly "+i,b.mtime_ns.$p196_json_number==="unsafe-integer"&&
      b.ctime_ns.$p196_json_number==="unsafe-integer"&&/^\d{19}$/.test(b.mtime_ns.source)&&/^\d{19}$/.test(b.ctime_ns.source));
  }
  check("seven metadata products sum165282 bytes",extra.product_bytes===165282&&sizes.reduce((a,b)=>a+b,0)===165282);
  check("original239 full441 fingerprints retained in raw record",Object.keys(rawImported.all441_product_fingerprints_before).length===441&&
    Object.keys(rawImported.all441_product_fingerprints_after).length===441);
  check("historical carrier stays spent and unacquired",eq(extra.historical239.artifact_locator_only,spec.artifact)&&
    extra.historical239.artifact_spent===true&&extra.historical239.reacquisition_authorized===false&&
    extra.historical239.large_raw_acceptance_read_in_this_preparation===false);
  check("root170 and independent204 authority locators retained",eq(extra.historical239.root_evidence,spec.root_evidence)&&
    spec.root_evidence.check_count===170&&spec.root_evidence.independent_index==="4e0694017e832486cc59397a1f3426067cac5335");
  const inverse=input.full_creation_inverse;
  const expectedFiles=new Map(Object.entries(input.documents).map(([name,content])=>[input.packet+"/"+name,content]));
  targets.forEach(t=>{expectedFiles.set(t.source_copy_path,R[t.source_record].content);expectedFiles.set(t.audit_copy_path,R[t.audit_record].content);});
  check("complete14 checkpoint-file creation coverage",inverse.file_count===14&&inverse.whole_file_creation_count===14&&
    inverse.files.length===14&&expectedFiles.size===14&&new Set(inverse.files.map(f=>f.path)).size===14);
  for(const f of inverse.files){
    check("full forward/inverse literal "+f.path,f.before===""&&eq(id(f.before),f.before_identity)&&
      expectedFiles.get(f.path)===f.after&&eq(id(f.after),f.after_identity));
    if(f.kind.endsWith("_copy"))check("original proof/audit copy preserved "+f.path,
      f.original_blob===f.after_identity.computed_git_blob&&expectedPins.concat(expectedAuditPins).includes(f.original_blob));
  }
  check("native5 baseline blobs are protected originals",inverse.protected_originals.native5_index===R.native5Index.git_blob&&
    inverse.protected_originals.native5_inventory===R.native5Inventory.git_blob&&inverse.protected_originals.native5_constants===R.native5Constants.git_blob);
  check("all future runtime bindings null",Object.entries(scope.runtime).every(([k,v])=>k==="ready"?v===false:v===null)&&
    Object.entries(extra.future).every(([k,v])=>k==="ready"?v===false:v===null)&&
    Object.entries(input.runtime).every(([k,v])=>k==="ready"?v===false:v===null)&&graph.runtime_input_admission===null);
  check("no runtime/provider/host/ref proof work",Object.values(input.operations).every(v=>v===false)&&
    scope.operations.lean_invocations===0&&scope.operations.accepted_proof_replays===0&&scope.operations.provider_requests===0&&
    scope.operations.archive_reads===0&&scope.operations.binary_product_reads===0&&scope.operations.ref_mutations===0&&
    scope.operations.workflow_changes===0&&scope.operations.source_proof_edits===0&&scope.operations.new_census_queries===0);
  check("no mathematical source or resource change",scope.new_proof_authoring===false&&scope.proposed_resource_changes===null&&
    interfaces.source_or_audit_edits===0&&inverse.source_proof_edits===0&&inverse.audit_edits===0);
  return {schema:"p196-exact-nine-five-source-author-checks-v1",status:"PASS_SOURCE_ONLY_NATIVE5_PENDING",
    checks_passed:checks.length,checks_failed:0,checks,
    counts:{fresh_sources:5,full_endpoints:5,explicit_arguments:53,recursive_source_nodes:13,
      pending_native5_modules:5,retained_native5_arguments:59,historically_accepted_inputs:3,
      additional_accepted_module:1,additional_product_metadata_records:7,full_checkpoint_creations:14},
    audit_proof_styles:{tactic:4,direct_term:1},native:false,base:null,run:null,carrier:null,
    binary_product_reads:0,source_edits:0,provider_requests:0,ref_mutations:0};
}
