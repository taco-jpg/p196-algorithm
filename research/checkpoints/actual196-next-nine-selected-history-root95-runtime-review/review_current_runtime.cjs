function reviewCurrentRuntime(I,H) {
  const checks=[];
  const add=(name,passed)=>checks.push({name,passed:passed===true});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pin=H;
  function frames(label,before,after,fs){
    let forward=before;
    for(const f of fs){const n=forward.split(f.before).length-1;add(label+" frame "+f.id,n===f.count);forward=forward.split(f.before).join(f.after);}
    add(label+" whole forward",forward===after);
    let reverse=after;for(const f of [...fs].reverse()){const n=reverse.split(f.after).length-1;add(label+" inverse "+f.id,n===f.count);reverse=reverse.split(f.after).join(f.before);}
    add(label+" whole inverse",reverse===before);
  }
  frames("controller",I.baselineController,I.controller,I.controllerFrames);
  frames("workflow",I.baselineWorkflow,I.workflow,I.workflowFrames);
  frames("cache",I.baselineCache,I.cache,[{...I.cacheFrame,id:"current counts"}]);
  const stage=s=>{const a=s.indexOf("    def stage("),b=s.indexOf("\n    def ",a+8);return s.slice(a,b)+"\n";};
  add("literal native stage",stage(I.controller)===stage(I.baselineController));
  add("literal native stage hash",pin(stage(I.controller)).sha256==="70080dd2d6620a526914134aa1823674e0bb9be56857b2817c4f62e409ff6edc");
  add("current receipt counts",I.controller.includes('"modules":self.accepted,"endpoint_count":22,"explicit_imported_types":22,\n            "strict_compilations":9,"official_same_object_replays":9,"native_processes":27'));
  add("no stale final success counts",!I.controller.includes('"modules":self.accepted,"endpoint_count":8'));
  add("exact scope counts",I.scope.new_module_count===9&&I.scope.new_endpoint_count===22&&I.scope.new_native_stages===27&&I.scope.old_module_count===148);
  add("exact actual source",I.binding.source_commit===I.core&&I.contract.reviewed_commit===I.core);
  add("current controller pin",eq(pin(I.controller),Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,I.binding.controller[k]]))));
  add("current workflow pin",eq(pin(I.workflow),Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,I.binding.workflow[k]]))));
  add("current contract role set",eq(I.contract.roles,I.binding.roles));
  add("exact108 runtime roles",Object.keys(I.roles).length===108&&eq(Object.keys(I.roles).sort(),Object.keys(I.binding.roles).sort()));
  add("exact105 input pins",Object.keys(I.pins).length===105);
  for(const[role,name]of Object.entries(I.roles)){
    const r=I.binding.roles[role],leaf=I.binding.actual_role_leaves[role];
    add("actual role leaf "+role,r.path===I.prefix+"/"+name&&leaf.path===name&&leaf.type==="blob"&&leaf.sha===r.git_blob&&leaf.size===r.bytes);
    if(I.pins[name])add("current controller input pin "+role,eq(I.pins[name],{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
    else if(role==="original_provider")add("original provider literal",eq(r,I.priorReview.original_provider));
  }
  const modules=I.scope.targets.map(t=>t.module), endpoints=I.scope.targets.flatMap(t=>t.endpoints);
  add("nine ordered modules",modules.length===9&&new Set(modules).size===9);
  add("twenty-two ordered endpoints",endpoints.length===22&&new Set(endpoints).size===22);
  add("type inventory ordered modules",eq(I.types.modules.map(m=>m.module),modules));
  add("type inventory ordered endpoints",eq(I.types.modules.flatMap(m=>m.endpoints),endpoints));
  for(const target of I.scope.targets){
    const src=I.targets[target.module].source,audit=I.targets[target.module].audit;
    const tm=I.types.modules.find(x=>x.module===target.module);
    for(const role of ["source","audit"])add("whole target "+target.module+"/"+role,eq(pin(I.targets[target.module][role]),{bytes:target[role+"_bytes"],sha256:target[role+"_sha256"],git_blob:target[role+"_git_blob"]}));
    const imports=[...src.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
    add("exact target imports "+target.module,eq(imports,target.imports));
    add("source has no forbidden proof holes "+target.module,!/\b(sorry|admit|native_decide)\b/.test(src));
    for(const e of target.endpoints){
      const short=e.split(".").pop();
      add("full source type "+e,src.includes("theorem "+short+tm.raw_public_types[e]+":= by"));
      add("full imported type "+e,audit.includes("example"+tm.raw_expanded_types[e]+":= by"));
      add("complete imported caller "+e,audit.replace(/\s+/g," ").includes("exact "+e+" "+tm.argument_order[e].join(" ")));
      add("caller count "+e,tm.argument_order[e].length===tm.explicit_argument_counts[e]);
      add("both axiom requests "+e,src.includes("#print axioms "+e)&&audit.includes("#print axioms "+e));
    }
  }
  add("157-node project",I.project.project_order.length===157&&Object.keys(I.project.project_edges).length===157);
  add("302 P196 edges",Object.values(I.project.project_edges).reduce((n,x)=>n+x.length,0)===302);
  add("project admits exact148 old plus9 new",eq(I.project.project_order,I.union148.order.concat(modules)));
  add("closed topological project",I.project.project_order.every((m,i)=>I.project.project_edges[m].every(d=>I.project.project_order.indexOf(d)>=0&&I.project.project_order.indexOf(d)<i)));
  add("no unselected dependency",I.project.unselected_dependencies.length===0);
  add("old141 provider rows literal",eq(I.union148.providers.slice(0,141),I.union141.providers));
  add("exact148 source object pool",I.union148.provider_count===148&&I.union148.source_object_files===296);
  add("OneSix accepted provider not needed",!I.project.project_order.some(x=>x.endsWith(".OneSixFourteenNineReturnFrontier")));
  add("Seven helper exact authored source",eq(pin(I.helper),I.binding.new_seven_helper.pin));
  add("distinct helper integration review",I.helperReview.author==="Root95"&&I.helperReview.reviewer.includes("m191_runtime")&&I.helperReview.whole_27_frame_reconstruction.whole===true&&I.helperReview.whole_27_frame_reconstruction.frames===27&&eq(I.helperReview.whole_27_frame_reconstruction.pin,pin(I.helper))&&I.helperReview.current_local_adapter_observations.length===21&&I.helperReview.current_local_adapter_observations.every(x=>x.passed===true));
  add("Seven helper calls data cache",I.helper.includes("raw = cache.read(origin, cap)")&&!/\b(subprocess|eval|exec)\s*\(/.test(I.helper));
  add("Seven helper actual local authority",I.helper.includes('native["schema"] == "p196-root95-local-native-result-v1"')&&I.helper.includes('native["status"] == "COMPILE_REPLAY_AUDIT_PASS"'));
  add("new seven installed as imports only",I.controller.includes('assert module not in old and module not in EXPECTED_MODULES')&&I.controller.includes('assert canonical_json({m:old[m] for m in EXPECTED_UNION141_MODULES})==old141_snapshot'));
  add("current cache metadata",I.binding.cache.address_count===842&&I.binding.cache.original_commit_count===228&&I.binding.cache.opaque_members===70);
  add("recorded historical cache unchanged",I.binding.cache.all759_historical_entries_literal===true&&I.binding.cache.all205_historical_metadata_literal===true);
  add("five scope freeze fields only",eq(I.contract.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
  add("unchanged native limits",I.workflow.includes("ulimit -v 8388608")&&I.workflow.includes("ulimit -t 1200")&&I.workflow.includes("timeout --signal=TERM --kill-after=10s 1200"));
  add("actual final source controller reconstructed",I.controllerFrames.length===44&&I.workflowFrames.length===5);
  return {status:checks.every(c=>c.passed)?"CURRENT_ROOT_SOURCE_CHECKS_PASS":"CURRENT_ROOT_SOURCE_CHECKS_FAILED",checks_passed:checks.filter(c=>c.passed).length,checks_failed:checks.filter(c=>!c.passed).length,checks,blockers:checks.filter(c=>!c.passed).map(c=>c.name)};
}
module.exports={reviewCurrentRuntime};
