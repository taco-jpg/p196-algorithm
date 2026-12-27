function validateNative651(input) {
  const {hash,old_author,texts,control_rows,provider_rows,provider_texts}=input;
  const checks=[],check=(name,pass)=>{checks.push({name,pass:!!pass});};
  const parse=p=>{if(typeof texts[p]!=="string")throw Error("Missing text "+p);return JSON.parse(texts[p]);};
  const plan=parse("target_plan.json"),core=parse("core693.json"),closure=parse("accepted360_closure.json"),catalog=parse("provider_catalog.json");
  const previous=JSON.parse(old_author.full_changed_and_added_texts["target_plan.json"]);
  const oldCore=JSON.parse(old_author.full_changed_and_added_texts["core684.json"]);
  const oldRows=new Map(old_author.control_files.map(r=>[r.path,r]));
  const nowRows=new Map(control_rows.map(r=>[r.path,r]));
  const providerRows=new Map(provider_rows.map(r=>[r.path,r]));
  const identity=(name,text,row)=>{const id=hash(text);check(name+" bytes",id.bytes===row.bytes);check(name+" sha256",id.sha256===row.sha256);check(name+" Git",id.git_blob===(row.git_blob??row.sha));};
  check("authority693 count",core.accepted_count===693&&core.pairs.length===693);
  check("authority old684 literal prefix",JSON.stringify(core.pairs.slice(0,684))===JSON.stringify(oldCore.pairs));
  const auth=new Map(core.pairs.map((r,i)=>[r.module,{...r,ordinal:i+1}]));
  check("authority693 unique",auth.size===693);
  check("closure360 unique",closure.pairs.length===360&&new Set(closure.pairs.map(r=>r.module)).size===360);
  const accepted=new Set();
  for(const r of closure.pairs) {
    const a=auth.get(r.module);
    check("current source "+r.module,!!a&&a.source_sha256===r.source_sha256);
    check("current object "+r.module,!!a&&a.object_sha256===r.object_sha256);
    check("current ordinal/imports "+r.module,!!a&&a.ordinal===r.ordinal&&JSON.stringify(a.imports)===JSON.stringify(r.imports));
    check("accepted topological imports "+r.module,r.imports.filter(x=>x.startsWith("P196.")).every(x=>accepted.has(x)));
    accepted.add(r.module);
  }
  check("32 pending targets",plan.targets.length===32&&new Set(plan.targets.map(r=>r.module)).size===32);
  check("371 bodies",plan.targets.reduce((n,r)=>n+r.theorem_body_count,0)===371);
  check("210 audits",plan.targets.reduce((n,r)=>n+r.expected_audits.length,0)===210);
  check("877646 source bytes",plan.targets.reduce((n,r)=>n+r.source_bytes,0)===877646);
  const available=new Set(accepted),newSeen=new Set(),reachable=new Set();
  function visit(m) {
    if(!m.startsWith("P196.")||newSeen.has(m)||reachable.has(m))return;
    const a=auth.get(m);if(!a)throw Error("Unbound accepted import "+m);
    reachable.add(m);a.imports.forEach(visit);
  }
  for(let i=0;i<plan.targets.length;i++) {
    const r=plan.targets[i],before=previous.targets[i+9];
    check("exact new position "+r.module,r.position===i+1&&r.previous_native650_position===i+10);
    check("not accepted target "+r.module,!auth.has(r.module));
    check("new import order "+r.module,r.direct_imports.filter(m=>m.startsWith("P196.")).every(m=>available.has(m)));
    r.direct_imports.forEach(visit);available.add(r.module);newSeen.add(r.module);
    check("literal audit names "+r.module,JSON.stringify(r.expected_audits)===JSON.stringify(before.expected_audits));
    check("literal source imports "+r.module,JSON.stringify(r.direct_imports)===JSON.stringify(before.direct_imports));
    const actual=nowRows.get(r.source_file);
    check("source identity "+r.module,!!actual&&actual.bytes===r.source_bytes&&actual.sha256===r.source_sha256&&actual.git_blob===r.source_git_blob);
    if(i>0) {
      const b=JSON.parse(JSON.stringify(before)),a=JSON.parse(JSON.stringify(r));
      delete b.position;delete a.position;delete a.previous_native650_position;
      check("other31 whole target record "+r.module,JSON.stringify(a)===JSON.stringify(b));
    }
  }
  check("minimal360 accepted closure",reachable.size===360&&[...accepted].every(m=>reachable.has(m)));
  check("exact single provider",plan.providers.length===1&&plan.providers[0].id==="original650");
  check("provider catalog count",catalog.union_pairs===360&&catalog.selected_pairs===360&&Object.keys(catalog.providers).join(",")==="original650");
  const pairs=catalog.providers.original650;
  check("provider catalog 360 ordered rows",pairs.length===360);
  let bytes=0;
  for(let i=0;i<pairs.length;i++) {
    const r=pairs[i],c=closure.pairs[i],a=auth.get(r.module);
    check("provider order "+i,r.module===c.module);
    check("provider exact source "+i,r.source.sha256===a.source_sha256);
    check("provider exact object "+i,r.object.sha256===a.object_sha256);
    check("provider exact tuple "+i,r.ordinal===c.ordinal&&JSON.stringify(r.imports)===JSON.stringify(c.imports));
    check("provider copied readonly modes "+i,r.source.mode==="0444"&&r.object.mode==="0444");
    bytes+=r.source.bytes+r.object.bytes;
  }
  check("provider selected proof bytes",bytes===293945509&&plan.provider_catalog.selected_bytes===bytes);
  const p=plan.providers[0],pm=parse(p.input_manifest_file);
  identity("provider input manifest",texts[p.input_manifest_file],{bytes:hash(texts[p.input_manifest_file]).bytes,sha256:p.input_manifest_sha256,git_blob:hash(texts[p.input_manifest_file]).git_blob});
  for(const r of pm.files) {
    const ar=providerRows.get(r.path);
    check("provider actual input row "+r.path,!!ar&&ar.bytes===r.bytes&&ar.sha256===r.sha256&&ar.git_blob===r.git_blob);
    if(provider_texts&&typeof provider_texts[r.path]==="string")identity("provider input text "+r.path,provider_texts[r.path],r);
  }
  check("literal resource dictionary",JSON.stringify(plan.resources)===JSON.stringify(previous.resources));
  check("exact runtime pins",JSON.stringify({...plan.runtime,transport:previous.runtime.transport})===JSON.stringify(previous.runtime));
  check("new runtime source artifact",plan.runtime.transport.transport_artifact_id===17994162047&&plan.runtime.transport.kind==="ORIGINAL650_PROVIDER_SAVED_RUNTIME_ZIP");
  check("runtime no download",plan.runtime.transport.additional_downloads===0);
  check("builder32",plan.builder.invocation_count===32);
  check("builder source literal",plan.builder.sha256===previous.builder.sha256&&plan.builder.git_blob===previous.builder.git_blob);
  const parseFunctions=s=>{const m=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)];return m.map((r,i)=>({name:r[1],body:s.slice(r.index,m[i+1]?.index??s.length)}));};
  let total=0,literal=0;
  const expectedChanged=new Set(["run_new_targets.py/verify_providers","run_new_targets.py/validate_authority","run_new_targets.py/run","run_new_targets.py/main","restore_runtime36.py/restore","restore_runtime36.py/main","validate_static.py/main"]);
  for(const path of ["run_new_targets.py","restore_runtime36.py","validate_static.py"]) {
    const before=parseFunctions(old_author.full_changed_and_added_texts[path]),after=parseFunctions(texts[path]);
    check("same function list "+path,JSON.stringify(before.map(x=>x.name))===JSON.stringify(after.map(x=>x.name)));
    for(let i=0;i<before.length;i++) {
      total++;const same=before[i].body===after[i].body;if(same)literal++;
      check("function delta scope "+path+"/"+before[i].name,same!==expectedChanged.has(path+"/"+before[i].name));
    }
  }
  check("29 complete functions",total===29);check("22 literal functions",literal===22);
  const runner=texts["run_new_targets.py"],runtime=texts["restore_runtime36.py"],preflight=texts["validate_static.py"];
  check("strict staged720",runner.includes("len(actual_staged) == 720"));
  check("exact provider disk2191009024",runner.includes('receipt["transport_disk_free_before"] >= 2191009024'));
  check("exact archive bound1269538073",runner.includes('receipt["actual_archive_expanded_bytes"] <= 1269538073'));
  check("runtime artifact ID comes from provider",runtime.includes('rec["transport_artifact_id"] = provider["receipt_expected"]["artifact_id"]'));
  check("runner transport ID equality",runner.includes('runtime["transport_artifact_id"] ==\n                    plan["providers"][0]["receipt_expected"]["artifact_id"] and'));
  check("runner transport SHA equality",runner.includes('runtime["transport_artifact_sha256"] ==\n                    plan["providers"][0]["receipt_expected"]["actual_zip_sha256"] and'));
  const planId=hash(texts["target_plan.json"]);
  check("runner PLAN_SHA",runner.includes('PLAN_SHA = "'+planId.sha256+'"'));
  check("restore PLAN_SHA",runtime.includes('PLAN_SHA = "'+planId.sha256+'"'));
  check("runner CORE_SHA",runner.includes('CORE_SHA = "'+hash(texts["core693.json"]).sha256+'"'));
  check("no unresolved subject placeholders",![runner,runtime,preflight,texts["workflow.template.yml.txt"]].some(s=>s.includes("__NATIVE651_")));
  const manifest=parse("controls_manifest.json");
  const manifestSet=new Set();
  for(const r of manifest.files) {
    const actual=nowRows.get(r.path);manifestSet.add(r.path);
    check("runtime manifest exact row "+r.path,!!actual&&actual.bytes===r.bytes&&actual.sha256===r.sha256&&actual.git_blob===r.git_blob);
  }
  check("runtime manifest unique",manifestSet.size===manifest.files.length);
  for(const pth of ["target_plan.json","run_new_targets.py","restore_runtime36.py","validate_static.py","core693.json","accepted360_closure.json","provider_catalog.json","provider_inputs/original650.json"])check("runtime required "+pth,manifestSet.has(pth));
  for(const r of old_author.control_files) {
    const actual=nowRows.get(r.path),key=actual&&actual.git_blob===r.git_blob?r.path:"author_evidence/native650_complete_predecessor/"+r.path,preserved=nowRows.get(key);
    check("whole978 inverse "+r.path,!!preserved&&preserved.bytes===r.bytes&&preserved.sha256===r.sha256&&preserved.git_blob===r.git_blob&&preserved.mode===r.mode);
  }
  for(const [path,t] of Object.entries(texts)){const r=nowRows.get(path);if(r)identity("current text "+path,t,r);}
  const w=texts["workflow.template.yml.txt"];
  check("six named workflow steps",(w.match(/^      - name:/gm)||[]).length===6);
  check("unique branch",w.includes("refs/heads/ci/ffba-middle-fifteen-native651-20261223")&&w.includes("github.run_attempt == 1"));
  check("workflow runtime manifest pin",w.includes(hash(texts["controls_manifest.json"]).sha256));
  check("one full enclosing ZIP exclusion",(w.match(/^\s+!\$\{\{/gm)||[]).length===1&&w.includes("!${{ runner.temp }}/p196_native651_original650_copy360/P196_Original650_52155105629.zip"));
  check("provider one invocation",(w.match(/python3 -I "\$packet\/copy_original650_selected360\.py"/g)||[]).length===1);
  check("no accepted replay",plan.acceptance.recompile_accepted===false&&plan.acceptance.replay_accepted===false&&plan.acceptance.automatic_catalog_append===false);
  return {schema:"p196-native651-current-author-validation/v1",checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,rows:checks,subject_executions:0,original_endpoint_calls:0,candidate_actions:0,ref_actions:0};
}
