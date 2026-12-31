function checkGuard19Delivery(I,H) {
  const rows=[];
  const check=(label,pass)=>rows.push({label,pass:!!pass});
  const pin=p=>p&&({git_blob:p.git_blob||p.sha,bytes:p.bytes,sha256:p.sha256});
  const same=(a,b)=>H.equal(pin(a),pin(b));
  const A=I.api, X=I.index, M=I.map, E=[...M.entries,...I.append.entries];
  const current=Object.fromEntries(I.currentInputs.materials.map(x=>[x.label,x.pin]));
  const restore=Object.fromEntries(I.restorerInputs.materials.map(x=>[x.label,x.pin]));
  const links={
    controller:A.subject.controller,workflow:A.subject.workflow,authority:A.subject.authority,
    activation_template:A.subject.activation_template,interface:A.interface,
    manifest:A.manifest.pin,selection:A.selection,source_bundle:A.complete_current_source_bundle.pin,
    full_public_types:A.complete_public_type_contracts.pin,dependency_graph:A.exact_dependency_graph.pin,
    restoration_helper:A.copy_only_restoration.helper,snapshot_descriptor:A.copy_only_restoration.descriptor,
    nonreentry_context:A.source_nonreentry.context,controller_inverse:A.whole_controller_inverse,
    workflow_inverse:A.whole_workflow_inverse,restorer_addition_inverse:A.copy_only_restoration.complete_addition_inverse,
    checker:A.checker,checker_inputs:A.checker_inputs,checks:A.checks,author_review:A.review,
    checker_development:A.checker_development
  };
  for(const [k,p] of Object.entries(links))check("INDEX exact "+k,same(X[k],p));
  const joins=[
    [A.subject.controller,"controller"],[A.subject.workflow,"workflow"],[A.subject.authority,"authority"],
    [A.subject.activation_template,"template"],[A.interface,"interface"],[A.manifest.pin,"manifest"],
    [A.selection,"selection"],[A.complete_current_source_bundle.pin,"source_bundle"],
    [A.complete_public_type_contracts.pin,"types"],[A.exact_dependency_graph.pin,"graph"],
    [A.copy_only_restoration.helper,"helper"],[A.copy_only_restoration.descriptor,"descriptor"],
    [A.source_nonreentry.context,"consumed"],[A.whole_controller_inverse,"controller_inverse"],
    [A.whole_workflow_inverse,"workflow_inverse"],[A.copy_only_restoration.complete_addition_inverse,"restorer_inverse"]
  ];
  for(const [p,k] of joins)check("Final API joins saved whole-review "+k,same(p,current[k]));
  check("Restoration adoption joins saved review",same(A.copy_only_restoration.original_guard18_adoption,restore.adoption));
  check("Restoration inventory joins saved review",same(A.copy_only_restoration.original_guard18_inventory,restore.inventory));
  const snapshots=[
    ["controller",A.subject.controller_text,A.subject.controller],
    ["workflow",A.subject.workflow_text,A.subject.workflow],
    ["authority",JSON.stringify(A.subject.authority_document,null,2)+"\n",A.subject.authority],
    ["template",JSON.stringify(A.subject.activation_template_document,null,2)+"\n",A.subject.activation_template],
    ["manifest",JSON.stringify(A.manifest.document,null,2)+"\n",A.manifest.pin],
    ["source bundle",JSON.stringify(A.complete_current_source_bundle.document,null,2)+"\n",A.complete_current_source_bundle.pin],
    ["types",JSON.stringify(A.complete_public_type_contracts.document,null,2)+"\n",A.complete_public_type_contracts.pin],
    ["graph",JSON.stringify(A.exact_dependency_graph.document,null,2)+"\n",A.exact_dependency_graph.pin],
    ["helper",A.copy_only_restoration.helper_text,A.copy_only_restoration.helper],
    ["descriptor",JSON.stringify(A.copy_only_restoration.descriptor_document,null,2)+"\n",A.copy_only_restoration.descriptor]
  ];
  for(const [n,t,p] of snapshots)check("Final complete embedded "+n+" identity",same(H.textPin(t),p));
  check("Exactly20 retained protocol contracts",A.retained_literal_protocols.length===20);
  for(const r of A.retained_literal_protocols){
    check("Retained contract identity "+r.name,same(H.textPin(r.full_declaration),r.identity));
    check("Retained contract occurs unchanged "+r.name,A.subject.controller_text.includes(r.full_declaration)&&r.literal_unchanged===true);
    check("Retained contract old controller "+r.name,same(r.origin_controller,current.old_controller));
  }
  const expected=[
    ["OriginalScalarInterior","2ff8b437da415064f17d25325d041bed2bcd82b6","bc2e18d69dbb35bb6ad3b2efa8cd9cb002ae79d5",11,7],
    ["AllLabelStockPump","8a9c55a138eed91b1f15caf2493351fd1a602fdc","f64e60d547fb43657f3b94203f04bd011e2c338f",4,3],
    ["HomogeneousIntervalReplacement","8a92ab1792c862fda780acc69f10dfb56c253d36","dc4be5d8412642013495e1d0e86188b90b2b1d84",15,13],
    ["EvenHeadOneContinuation","d8b1701a736363c1f721958da05b2403fa091a94","9b512ae63070c89be171d50c0dc90b96667d81c3",24,18],
    ["GrowingCollarNineActualTransfer","ae63554b5587bc88ef9972c04cd1bc1ff0d7734c","60c87e6f75e58a08a326371147c22d482fbeb4eb",20,11]
  ];
  const bundle=A.complete_current_source_bundle.document.rows, order=A.manifest.document.build_order;
  check("Exactly five final subjects",bundle.length===5&&order.length===5&&A.current_source_and_driver_peers.length===5);
  for(let i=0;i<expected.length;i++){
    const [n,s,d,t,a]=expected[i],b=bundle[i],r=order[i],p=A.current_source_and_driver_peers[i];
    check("Fixed order "+n,b.module==="P196.OriginalArithmeticGuard."+n&&b.module===r.module&&p.module===r.module);
    check("Exact source identity "+n,b.source.git_blob===s&&same(H.textPin(b.full_source),b.source)&&same(r.source,b.source)&&same(p.source,b.source));
    check("Exact driver identity "+n,b.driver.source.git_blob===d&&same(H.textPin(b.full_driver),b.driver.source)&&same(r.public_type_audit.source,b.driver.source));
    check("Exact type/audit counts "+n,r.public_type_count===t&&r.audits.length===a);
    for(const k of ["author_api","independent_peer","source_authority_binding","driver_authority"])check("Peer interface "+n+" "+k,H.equal(p[k],r[k]));
  }
  check("Fixed source bytes",bundle.reduce((s,r)=>s+r.source.bytes,0)===68704);
  check("Fixed driver bytes",bundle.reduce((s,r)=>s+r.driver.source.bytes,0)===32212);
  const counts=A.counts;
  for(const [k,v] of Object.entries({restored_qualified_objects:58,native_qualified_objects:37,external_original_objects:21,restored_object_bytes:44989448,new_guard_sources:5,source_bytes:68704,total_source_ordered_axioms:52,new_public_types:74,driver_bytes:32212,old_source_or_type_replays:0,external_new_full_public_type_credit:0})){
    check("Exact final count "+k,counts[k]===v);
  }
  check("INDEX and manifest counts exact",H.equal(X.counts,counts)&&H.equal(A.manifest.document.counts,counts));
  check("Author checks758/0",I.authorChecks.comparisons===758&&I.authorChecks.findings.length===0);
  check("Author review758/0",I.authorReview.comparisons===758&&I.authorReview.findings.length===0);
  check("No execution claim",Object.values(A.execution).every(x=>x===false));
  check("Historical review counts preserved",I.previousResults.map(x=>x.comparisons).join(",")==="1236,742,76"&&I.previousResults.every(x=>x.findings.length===0));
  const known=[...I.currentInputs.materials,...I.restorerInputs.materials].map(x=>x.pin);
  known.push(...Object.values(links),X.work,...I.readbacks.map(x=>x.pin),...bundle.flatMap(x=>[x.source,x.driver.source]));
  const byHash=new Map(known.map(p=>[p.git_blob,p]));
  check("35 base plus2 append paths",M.entries.length===35&&I.append.entries.length===2&&E.length===37);
  check("37 unique paths",new Set(E.map(x=>x.path)).size===37);
  check("Map and append exclude activation",M.includes_activation===false&&M.includes_live_workflow_path===false&&I.append.includes_activation===false);
  for(const e of E){
    check("Safe immutable author placement "+e.path,e.path.startsWith("research/checkpoints/494839-original-guard19/")&&!e.path.split("/").includes("..")&&!e.path.endsWith("/ACTIVATE.json")&&e.mode==="100644"&&e.type==="blob");
    check("Exact author placement identity "+e.path,same(e,byHash.get(e.sha)));
  }
  check("Oversized fixture is only redundant checker fixture",E.filter(e=>e.sha==="b7f3976cf75de824b9430f452bf52b5141e6cc1d").length===1&&A.checker_inputs.git_blob==="b7f3976cf75de824b9430f452bf52b5141e6cc1d"&&!A.subject.controller_text.includes("b7f3976cf75de824b9430f452bf52b5141e6cc1d"));
  check("Handoff exact full API",same(I.handoff.full_api,I.apiPin));
  check("INDEX exact full API",same(X.full_api,I.apiPin));
  check("Handoff exact index and map",same(I.handoff.index,I.indexPin)&&same(I.handoff.map,I.mapPin));
  check("Handoff counts and original35 map size",H.equal(I.handoff.counts,counts)&&I.handoff.publication_paths===35);
  for(const k of ["controller","workflow","authority","interface"])check("Handoff exact "+k,same(I.handoff[k],X[k]));
  check("Release frozen controller pin",I.frozen.controller.git_blob==="aad7314696c8885d9c20a2639e3674b177639254");
  check("Release frozen authority pin",I.frozen.authority.git_blob==="960023f10b9f51790d5968e3bef4c765f6501251");
  check("Release frozen workflow pin",I.frozen.workflow.git_blob==="2f4f57390c2458f018a55f1570fbd61151678610");
  check("Release freeze inverse pin",I.frozen.inverse.git_blob==="36b2c8f3b39b1e821b99a6a1c37cfbac5755b668");
  check("Frozen template inert",I.frozen.templateDocument.stage_commit===null);
  return {schema:"P196_GUARD19_FINAL_DELIVERY_PEER_CHECKS_V1",comparisons:rows.length,findings:rows.filter(x=>!x.pass),checks:rows,reviewed_code_execution:0,source_or_provider_execution:0,original_endpoint_requests:0};
}
