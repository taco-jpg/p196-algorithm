function validateHostedTransitionImageMetadata(x) {
  const checks={}, groups={}; let count=0;
  function need(ok, label, group="metadata") { if(!ok) throw new Error(label); count++; groups[group]=(groups[group]||0)+1; }
  const R=x.roots.R, req=x.requirements, plan=x.plan, input=x.inputs, inv=x.inventory, cr=x.compile;
  const destinations=new Map(req.destinations.map(r=>[r.path,r]));
  need(destinations.size===1823 && req.required_paths===1823,"1823 destinations","counts");
  need(Object.keys(req.contents).length===974 && req.distinct_payloads===974,"974 payloads","counts");
  need(Object.keys(plan.files).length===1822,"1822 strict files","counts");
  need(inv.modules.length===83 && Object.keys(plan.accepted_module_pins).length===83,"83 imports","counts");
  const expected={};
  for(const [p,row] of Object.entries(plan.files)) {
    need(!p.startsWith("/")&&!p.split("/").includes(".."),"strict relative path "+p,"strict_paths");
    const d=destinations.get(R+"/"+p); need(d && d.sha256===row.sha256 && d.bytes===row.bytes,"strict destination "+p,"strict_files");
    expected[p]=row.sha256;
  }
  for(const row of inv.modules) for(const kind of ["source","object"]) {
    const absolute=R+"/"+row[kind], d=destinations.get(absolute);
    need(d && d.sha256===row[kind+"_sha256"] && d.bytes===row[kind+"_bytes"],"import pair "+row.module+" "+kind,"imports");
    need(plan.accepted_module_pins[row.module][kind]===row[kind+"_sha256"],"import pin "+row.module+" "+kind,"import_pins");
    need(!(absolute in expected),"distinct absolute key "+absolute,"absolute_keys");
    expected[absolute]=row[kind+"_sha256"];
  }
  need(Object.keys(expected).length===1988,"1988 expected keys","counts");
  for(const r of input.protected_files) {
    const d=destinations.get(r.path); need(d&&d.sha256===r.sha256,"original input "+r.path,"original_inputs");
  }
  need(input.protected_files.length===1566,"1566 original input rows","counts");
  need(Object.keys(cr.protected_inputs_before).length===1567 && Object.keys(cr.protected_inputs_after).length===1567,"1567 compile maps","counts");
  for(const [p,h] of Object.entries(cr.protected_inputs_before)) {
    need(cr.protected_inputs_after[p]===h,"compile unchanged "+p,"compile_maps");
    const abs=p.startsWith("/")?p:R+"/"+p, d=destinations.get(abs);
    need(d&&d.sha256===h,"compile destination "+p,"compile_destinations");
    const rel=abs.slice(R.length+1); need(expected[p]===h || expected[rel]===h,"compile strict coverage "+p,"compile_strict");
  }
  for(const [p,h] of Object.entries(x.jointPrimary.protected_inputs)) need(expected[p]===h,"inherited original key "+p,"joint_keys");
  need(Object.keys(x.jointPrimary.protected_inputs).length===1701,"1701 inherited Joint keys","counts");
  const modules=plan.closures.ProfileTransitionImage;
  need(Object.keys(modules).length===84,"84 module closure","counts");
  for(const row of inv.modules) need(modules[row.module].source===row.source_sha256 && modules[row.module].object===row.object_sha256,"closure "+row.module,"closure");
  const target=plan.modules[0];
  need(modules[target.module].object===cr.object_sha256 && modules[target.module].source===cr.source_sha256,"target closure","target");
  need(cr.object_sha256===x.hostedPlan.object_sha256 && cr.object_bytes===114272,"actual original object","target");
  need(target.source_sha256===x.hostedPlan.source_sha256 && target.object_sha256===x.hostedPlan.object_sha256,"source/object bound","target");
  need(target.endpoints.length===4 && x.hostedPlan.endpoints.length===4,"four endpoints","counts");
  need(x.hostedPlan.endpoints.every((q,i)=>q===target.namespace+"."+target.endpoints[i]),"qualified order","endpoints");
  need(x.rootReview.status==="PASS_PROFILE_TRANSITION_IMAGE_ORIGINAL_COMPILE_ACCEPTANCE"&&x.rootReview.official_replay===false&&x.rootReview.full_kernel_acceptance===false,"Root compiled-only boundary","reviews");
  need(x.freezerReview.status==="PASS_PROFILE_TRANSITION_IMAGE_ACTUAL_FREEZER_SOURCE"&&x.freezerReview.proof_calls===0,"freezer review","reviews");
  need(x.freezerReview.freezer_sha256===x.hostedPlan.freezer_sha256,"review exact freezer","reviews");
  const ready=x.hostedPlan.original_runtime_ready, rd=destinations.get(ready.path);
  need(rd&&rd.sha256===ready.sha256&&rd.bytes===ready.bytes,"original READY preserved","runtime");
  const fresh=x.hostedPlan.new_official_runtime_directory;
  need(!req.destinations.some(d=>d.path===fresh||d.path.startsWith(fresh+"/")),"fresh runtime disjoint","runtime");
  need(x.parentInventory.files.length===48,"48 original compile preparation files","compile_source");
  for(const row of x.parentInventory.files) need(typeof row.path==="string" && /^[0-9a-f]{40}$/.test(row.git_blob||row.blob||"") && row.bytes>=0,"original explicit source path "+row.path,"compile_source");
  const omitted=req.destinations.filter(d=>!plan.files[d.path.slice(R.length+1)]);
  need(omitted.length===1 && omitted[0].path===x.roots.D+"/first_compile_contract.json","only redundant canonical contract omitted","strict_paths");
  return {receipt:{schema:"p196-transition-image-hosted-first-official-source-map-validation-v1",status:"PASS_SOURCE_METADATA_ONLY",total_checks:count,groups,restoration_paths:1823,distinct_payloads:974,original_input_paths:1566,original_compile_map:1567,inherited_joint_keys:1701,strict_relative_files:1822,absolute_import_keys:166,expected_official_keys:1988,accepted_imports:83,complete_closure:84,endpoints:4,original_object_sha256:cr.object_sha256,original_object_bytes:cr.object_bytes,expected_metadata_status:"SOURCE_DERIVED_EXPECTED_BYTES_NOT_AN_ACTUAL_FREEZE",actual_freezer_calls:0,restoration_calls:0,compiler_calls:0,checker_calls:0,proof_calls:0,archive_reads:0,original_log_calls:0,actual_official_acceptance:false},expected};
}
