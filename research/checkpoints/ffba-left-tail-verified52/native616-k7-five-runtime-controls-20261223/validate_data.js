function validateK7Five(input) {
  const {files, baseline, providerRows, providerFiles, oldWorkflows, H} = input;
  const checks = [];
  function check(id, ok) {
    checks.push({id, pass: !!ok});
    if (!ok) throw new Error("Validation failed: " + id);
  }
  const equal = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const parse = p => JSON.parse(files[p]);
  const size = s => H.utf8(s).length;
  const git = s => H.gitBlobOfText(s,H.utf8);
  function body(s,n) {
    const start=s.indexOf("def "+n+"("), next=s.indexOf("\ndef ",start+1);
    check("body-present/"+n,start>=0);
    return s.slice(start,next<0?s.length:next).trimEnd()+"\n";
  }
  function apply(text,hunks,inverse) {
    const a=text.split("\n"),out=[];let pos=0;
    for(const h of hunks){
      const start=inverse?h.new_start:h.old_start;
      const from=inverse?h.new_lines:h.old_lines,to=inverse?h.old_lines:h.new_lines;
      check("hunk-context/"+checks.length,a.slice(start,start+from.length).join("\n")===from.join("\n"));
      out.push(...a.slice(pos,start),...to);pos=start+from.length;
    }
    out.push(...a.slice(pos));return out.join("\n");
  }
  const plan=parse("target_plan.json"), core=parse("core615.json");
  const authority=new Map(core.pairs.map((r,i)=>[r.module,{...r,ordinal:i+1}]));
  check("core615-pin",H.sha256(files["core615.json"])==="c8b0a76db3a049d895f828956a1dbdbaf33b7f5496363a4e73ea9f5a333b791e"&&git(files["core615.json"])==="dec148d28b044e4f9bd8f0ea0da3ecbca705cc2e"&&size(files["core615.json"])===262725);
  check("core615-cardinality",core.accepted_count===615&&authority.size===615);
  const oldCore=JSON.parse(baseline["core614.json"]);
  check("literal614-prefix",equal(core.pairs.slice(0,614),oldCore.pairs));
  check("current-authority-count",plan.accepted_catalog_unchanged===615&&plan.authority.core_sha256===H.sha256(files["core615.json"]));
  check("original615-acceptance-pin",H.sha256(files["adopted_authority/current_native_acceptance.json"])==="d98eeff9e56d28f4b1090bf9432a3889f059ec0f9d8a4c03100f2a0b3eafa380");
  check("complete-baseline-root-peer-pin",H.sha256(files["adopted_peers/native615r1_root_control_review.json"])==="3b882bf92cefc193f43718e73eb0408267cae7956b4df3697a3dd5d1472d4124");
  check("actual-successful-baseline-binding",H.sha256(files["history/native615r1_actual_candidate_binding.json"])==="30de713e2e0f79f8e979f5b210b5df131e71cd5b3217f74121a1137531cf8220");
  const closure=parse("accepted269_closure.json"), selection=parse("source_selection.json");
  check("historical269-literal-pin",H.sha256(files["accepted269_closure.json"])==="1ac6a63124475fba949d9a75a0d1e336bf2d2f00ba696cc416538c756abd873b"&&git(files["accepted269_closure.json"])==="35ae3aa8e910bcca7e1c56d6c6e8df426a216fc1");
  check("source-selection-literal-pin",H.sha256(files["source_selection.json"])==="6ed20a88baa1eb15a4ac08761f957b1ec224d17f72c5ccd817232e93704ca458");
  const emitted=new Set();
  for(const row of closure.pairs){
    const a=authority.get(row.module);
    check("current-tuple/"+row.module,!!a&&!emitted.has(row.module)&&["imports","source_sha256","object_sha256"].every(k=>equal(a[k],row[k])));
    check("accepted-topology/"+row.module,row.imports.every(d=>!d.startsWith("P196.")||emitted.has(d)));
    emitted.add(row.module);
  }
  check("exact269-count",emitted.size===269&&closure.count===269);
  const prior=new Set(), reachable=new Set();
  function visit(m){
    if(!m.startsWith("P196.")||reachable.has(m))return;
    const row=authority.get(m);check("reachable-accepted/"+m,!!row);
    reachable.add(m);row.imports.forEach(visit);
  }
  check("five-targets",plan.targets.length===5&&selection.targets.length===5);
  for(let i=0;i<5;i++){
    const t=plan.targets[i], original=selection.targets[i], source=files[t.source_file];
    check("fixed-target/"+i,["module","source_sha256","source_git_blob","source_bytes","direct_imports","expected_audits"].every(k=>equal(t[k],original[k])));
    check("target-unaccepted/"+i,!authority.has(t.module)&&!prior.has(t.module));
    check("source-bytes/"+i,H.sha256(source)===t.source_sha256&&git(source)===t.source_git_blob&&size(source)===t.source_bytes);
    const imports=[...source.matchAll(/^import[ \t]+([A-Za-z_][A-Za-z_0-9.']*)[ \t]*$/gm)].map(m=>m[1]);
    check("source-imports/"+i,equal(imports,t.direct_imports));
    const audits=[...source.matchAll(/^#print axioms ([A-Za-z_][A-Za-z_0-9.']*)[ \t]*$/gm)].map(m=>m[1]);
    check("source-audits/"+i,equal(audits,t.expected_audits.map(n=>n.slice(n.lastIndexOf(".")+1))));
    for(const text of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"])check("source-options/"+i+"/"+text,source.includes(text));
    const peer=files[t.source_review.path];
    check("full-source-peer/"+i,H.sha256(peer)===t.peer_sha256&&git(peer)===t.peer_git_blob&&size(peer)===t.peer_bytes);
    t.direct_imports.forEach(d=>{if(d.startsWith("P196.")&&!prior.has(d))visit(d);});
    prior.add(t.module);
  }
  check("exact-reachable269",equal([...reachable].sort(),[...emitted].sort()));
  check("twenty-one-audits",plan.targets.reduce((n,t)=>n+t.expected_audits.length,0)===21);
  check("accepted615-not-imported",!emitted.has(core.pairs[614].module)&&!prior.has(core.pairs[614].module));
  const catalog=parse("provider_catalog.json"), union=new Map(), counts={};
  check("provider-catalog-pin",H.sha256(files["provider_catalog.json"])===plan.provider_catalog.sha256);
  check("three-provider-order",equal(plan.providers.map(p=>p.id),["original38","original50","original609"]));
  for(const p of plan.providers){
    const rows=catalog.providers[p.id];let bytes=0,selected=0,selectedBytes=0;
    check("provider-count/"+p.id,rows.length===p.pairs);
    const peer=files[p.peer.path];check("provider-peer/"+p.id,H.sha256(peer)===p.peer.sha256&&git(peer)===p.peer.git_blob);
    const inputs=parse(p.input_manifest_file);
    check("provider-input-manifest/"+p.id,H.sha256(files[p.input_manifest_file])===p.input_manifest_sha256);
    for(const pin of inputs.files){
      const row=providerRows.find(r=>r.provider===p.id&&r.path===pin.path);
      check("sibling-input/"+p.id+"/"+pin.path,!!row&&row.bytes===pin.bytes&&row.sha256===pin.sha256);
      const text=providerFiles[p.id][pin.path];
      if(typeof text==="string")check("retained-provider-text/"+p.id+"/"+pin.path,H.sha256(text)===pin.sha256&&size(text)===pin.bytes&&git(text)===row.git_blob);
      else check("retained-binary-part/"+pin.path,p.id==="original50"&&row.kind!=="text");
    }
    check("exact-provider-script/"+p.id,H.sha256(providerFiles[p.id][p.script])===p.script_sha256);
    for(const r of rows){
      const a=authority.get(r.module);
      check("provider-current-tuple/"+r.module,!!a&&!union.has(r.module)&&r.ordinal===a.ordinal&&["imports","source_sha256","object_sha256"].every(k=>equal(r[k],a[k])));
      for(const [kind,ext]of[["source",".lean"],["object",".olean"]]){
        const n=r[kind];
        check("provider-member/"+r.module+"/"+kind,n.relative===r.module.replaceAll(".","/")+ext&&n.sha256===r[kind+"_sha256"]&&n.mode==="0444"&&Number.isSafeInteger(n.bytes)&&n.bytes>0);
        if(p.id==="original38")check("original38-path/"+r.module+"/"+kind,n.member==="new_proof_gate/lean/"+n.relative&&Number.isInteger(n.crc32));
        if(p.id==="original50")check("original50-path/"+r.module+"/"+kind,n.member==="accepted_inputs/"+n.relative);
        if(p.id==="original609")check("original609-observed-suffix/"+kind,n.member_suffix==="p196_native609_raw_target/lean/"+n.relative&&n.member_prefix_status==="FIRST_OBSERVED_IN_EXACT_HASHED_ZIP"&&!Object.hasOwn(n,"member"));
        bytes+=n.bytes;
        if(emitted.has(r.module))selectedBytes+=n.bytes;
      }
      if(emitted.has(r.module))selected++;
      union.set(r.module,{...r,provider:p.id});
    }
    check("provider-total/"+p.id,bytes===p.bytes);
    counts[p.id]={available:rows.length,selected,bytes:selectedBytes};
  }
  check("disjoint283-union",union.size===283);
  check("all269-covered",[...emitted].every(m=>union.has(m)));
  check("exact-provider-selected-counts",equal(counts,plan.provider_catalog.coverage));
  const excluded=[...union.keys()].filter(m=>!emitted.has(m)).sort();
  check("fourteen-excluded",excluded.length===14&&equal(excluded,[...catalog.excluded_superset_modules].sort()));
  check("selected-byte-total",Object.values(counts).reduce((n,r)=>n+r.bytes,0)===144437012);
  check("all-provider-byte-total",plan.providers.reduce((n,p)=>n+p.bytes,0)===161789400);
  const attachment=parse("provider_sibling_attachment.json");
  check("provider-sibling-144",attachment.count===144&&providerRows.length===144&&equal(attachment.rows,providerRows));
  check("provider74-binary-parts",providerRows.filter(r=>r.kind!=="text").length===74&&attachment.binary_parts===74);
  check("provider-parent-absence",attachment.all_three_parent_directories_absent===true&&attachment.parent_commit==="7c1e1e4df37c80a5f7f22112d47e9757c4062b12");
  const delta=parse("control_delta.json");
  for(const d of delta.changes){
    check("delta-baseline/"+d.current_path,H.sha256(baseline[d.baseline_path])===d.baseline_sha256);
    check("delta-current/"+d.current_path,H.sha256(files[d.current_path])===d.current_sha256);
    check("whole-forward/"+d.current_path,apply(baseline[d.baseline_path],d.hunks,false)===files[d.current_path]);
    check("whole-inverse/"+d.current_path,apply(files[d.current_path],d.hunks,true)===baseline[d.baseline_path]);
  }
  for(const d of delta.unchanged_files)check("literal-file/"+d.path,files[d.path]===baseline[d.path]&&H.sha256(files[d.path])===d.sha256);
  check("README-not-unchanged",!delta.unchanged_files.some(x=>x.path==="README.md")&&delta.readme_is_changed_and_is_not_in_unchanged_files);
  for(const u of delta.literal_harness_utilities){
    const now=body(files["run_five_targets.py"],u.name), old=body(baseline["run_raw_target.py"],u.name);
    check("literal-harness/"+u.name,now===old&&H.sha256(now)===u.sha256&&size(now)===u.bytes);
  }
  check("eleven-literal-utilities",delta.literal_harness_utilities.length===11);
  check("preflight-one-block",delta.changes.find(r=>r.current_path==="validate_static.py").hunks.length===1);
  check("runtime-one-count",files["restore_runtime36.py"].replace("accepted_catalog_unchanged=615","accepted_catalog_unchanged=614")===baseline["restore_runtime36.py"]);
  check("resources-literal",equal(plan.resources,JSON.parse(baseline["target_plan.json"]).resources));
  check("runtime-tool-pins-literal",equal(plan.runtime,JSON.parse(baseline["target_plan.json"]).runtime));
  check("builder-literal",files["trusted_build.py"]===baseline["trusted_build.py"]&&H.sha256(files["trusted_build.py"])===plan.builder.sha256);
  const harness=files["run_five_targets.py"];
  check("harness-plan-pin",harness.includes('PLAN_SHA = "'+H.sha256(files["target_plan.json"])+'"'));
  check("harness-core-pin",harness.includes('CORE_SHA = "'+H.sha256(files["core615.json"])+'"'));
  check("one-build-call-in-ordered-loop",(harness.match(/builder\.build\(/g)||[]).length===1&&harness.includes('for index, target in enumerate(plan["targets"]):'));
  check("stops-first-failure",harness.includes('active.update(status="FAILED_OR_INCOMPLETE_ORIGINAL_EVIDENCE_RETAINED"')&&harness.includes('                raise\n'));
  check("existing-verifier-used-per-target",harness.includes("verify_success(dict(plan, target=target), root, source, original)"));
  check("predecessor-count-gate",harness.includes('require(len(report["completed_targets"]) == index,'));
  check("accepted-set-stage-only",harness.includes("len(actual_staged) == 538")&&harness.includes('for row in pairs:\n            for kind, suffix'));
  check("receipt-job-binding",harness.includes('receipt["new_job"] == job')&&harness.includes('runtime["new_job"] == report["new_job"]'));
  check("tokens-removed",harness.includes('builder.ENV.pop("P196_GITHUB_TOKEN", None)')&&harness.includes('builder.ENV.pop("GITHUB_TOKEN", None)'));
  const execution=parse("controls_manifest.json");
  for(const r of execution.files)check("execution-input/"+r.path,H.sha256(files[r.path])===r.sha256&&size(files[r.path])===r.bytes);
  check("six-python-asts",equal(execution.python_asts,["run_five_targets.py","restore_runtime36.py","validate_static.py","trusted_build.py","install_runtime36.py","historical_inventory_downloader.py"]));
  const syntax=parse("static_syntax_validation.json");
  check("syntax-only-no-native",syntax.status==="PASS_STATIC_SYNTAX_ONLY"&&syntax.project_imports===0&&syntax.provider_calls===0&&syntax.compiler_calls===0&&syntax.checker_calls===0);
  for(const row of syntax.rows){
    const name=row.path.split("/").at(-1);
    check("exact-syntax-text/"+name,H.sha256(files[name])===row.sha256&&size(files[name])===row.bytes);
  }
  const workflow=files["workflow.yml.txt"];
  for(const needle of ["contents: read","actions: read","persist-credentials: false","fetch-depth: 1","github.run_attempt == 1","cancel-in-progress: false","timeout-minutes: 120","timeout-minutes: 45","if: always()","timeout-minutes: 15","include-hidden-files: true","compression-level: 0","retention-days: 90","actions/checkout@11d5960a326750d5838078e36cf38b85af677262","actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"])check("workflow-preserved/"+needle,workflow.includes(needle));
  check("workflow-manifest",workflow.includes("--manifest-sha "+H.sha256(files["controls_manifest.json"])));
  check("workflow-fresh-branch",workflow.includes(plan.activation_branch)&&!workflow.includes("workflow_dispatch"));
  for(const p of plan.providers)check("workflow-provider/"+p.id,workflow.includes(p.packet_directory)&&workflow.includes('"$packet/'+p.script+'"'));
  for(const k of Object.values(plan.paths.provider_work_children).concat([plan.paths.runtime_work_child,plan.paths.new_target_work_child,plan.paths.preflight_work_child]))check("workflow-retention/"+k,workflow.slice(workflow.indexOf("- name: Preserve originals")).includes(k));
  check("offline50-no-token",!workflow.slice(workflow.indexOf("- name: Restore the existing50"),workflow.indexOf("- name: Copy only the retained original609")).includes("P196_GITHUB_TOKEN"));
  check("single-batch-command",(workflow.match(/run_five_targets\.py/g)||[]).length===1);
  const inventory=parse("inherited_workflow_inventory.json");
  check("57-old-workflows",inventory.count===57&&oldWorkflows.length===57&&equal(inventory.rows,oldWorkflows));
  check("no-active-workflow-file",Object.keys(files).every(p=>!p.startsWith(".github/")));
  check("no-catalog-append",plan.acceptance.automatic_catalog_append===false&&plan.acceptance.root_original_intake_required===true);
  return {schema:"p196-native616-data-validation/v1",status:"PASS_DATA_AND_STATIC_BINDINGS_ONLY",check_count:checks.length,checks,targets:5,audits:21,selected_accepted_pairs:269,provider_pairs:283,excluded_pairs:14,current_authority:615,compiler_calls:0,checker_calls:0,provider_calls:0,original_log_reads:0,ref_actions:0};
}
