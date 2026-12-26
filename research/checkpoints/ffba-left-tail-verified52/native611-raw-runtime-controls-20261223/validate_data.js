function validateNative611Delta(data, integrity) {
  const checks=[]; const ok=(name,value)=>{checks.push({name,pass:!!value});if(!value)throw new Error(name);};
  const sha=integrity.sha256;const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const b=data.baseline,n=data.files,p=data.plan,old=data.oldPlan;
  for(const row of data.delta.unchanged_files)ok("Unchanged "+row.path,n[row.path]===b[row.path]&&sha(n[row.path])===row.sha256);
  for(const field of data.delta.unchanged_fields)ok("Unchanged plan "+field,equal(p[field],old[field]));
  let original=n["run_raw_target.py"];
  for(const row of [...data.delta.harness.replacements].reverse()) {
    ok("Harness exact successor occurrence "+row.to,original.split(row.to).length-1===row.occurrences);
    original=original.split(row.to).join(row.from);
  }
  ok("Complete successful610 harness inverse",original===b["run_raw_target.py"]);
  ok("Complete successful610 runtime-wrapper inverse",n["restore_runtime36.py"].replace("accepted_catalog_unchanged=610","accepted_catalog_unchanged=609")===b["restore_runtime36.py"]);
  const oldLines=b["target_plan.json"].split("\n"),newLines=n["target_plan.json"].split("\n");
  for(const h of [...data.delta.plan.hunks].reverse()) {
    oldLines.splice(h.old_start,h.old_lines.length,...h.new_lines);
    newLines.splice(h.new_start,h.new_lines.length,...h.old_lines);
  }
  ok("Whole exact target plan forward delta",oldLines.join("\n")===n["target_plan.json"]);
  ok("Whole exact target plan inverse",newLines.join("\n")===b["target_plan.json"]);
  ok("Plan embedded digest",n["run_raw_target.py"].includes('PLAN_SHA = "'+sha(n["target_plan.json"])+'"'));
  ok("Current610 core authority",sha(n["core610.json"])===p.authority.core_sha256&&data.core.accepted_count===610);
  ok("Current610 intake adoption",sha(n["adopted_authority/native610_acceptance.json"])===p.authority.original610_acceptance_sha256);
  ok("Full source Root peer adoption",sha(n["adopted_peers/raw_root_extraction_peer.json"])===p.target.source_review.sha256);
  ok("Whole source identity",sha(n[p.target.source_file])===p.target.source_sha256&&integrity.utf8(n[p.target.source_file]).length===p.target.source_bytes);
  ok("Exact source imports",equal([...n[p.target.source_file].matchAll(/^import (.+)$/gm)].map(x=>x[1]),p.target.direct_imports));
  ok("Three exact expected source audits",equal([...n[p.target.source_file].matchAll(/^#print axioms (.+)$/gm)].map(x=>"UniformCapLeftTailDynamics.PhaseFiftyFourTrailingRaw."+x[1]),p.target.expected_audits)&&p.target.expected_audits.length===3);
  ok("Fixed11 closure bytes",sha(n["accepted11_closure.json"])===p.authority.closure_sha256&&data.closure.pairs.length===11);
  const catalog=new Map(data.core.pairs.map((q,i)=>[q.module,{q,ordinal:i+1}]));
  ok("No accepted target",!catalog.has(p.target.module));
  const seen=new Set();
  function visit(m){if(!m.startsWith("P196.")||seen.has(m))return;const r=catalog.get(m);if(!r)throw new Error("Unaccepted import "+m);for(const c of r.q.imports)visit(c);seen.add(m);}
  p.target.direct_imports.forEach(visit);
  ok("Exact minimal11 transitive closure",equal([...seen].sort(),data.closure.pairs.map(x=>x.module).sort()));
  for(const q of data.closure.pairs) {
    const a=catalog.get(q.module),copy=data.copySpec.pairs.find(r=>r.module===q.module);
    ok(q.module+": current610 complete tuple",a.ordinal===q.accepted_ordinal&&a.q.source_sha256===q.source_sha256&&a.q.object_sha256===q.object_sha256&&equal(a.q.imports,q.imports));
    ok(q.module+": selected original pair",!!copy&&copy.source_sha256===q.source_sha256&&copy.object_sha256===q.object_sha256&&equal(copy.imports,q.imports));
  }
  ok("No later raw object required",data.closure.maximum_ordinal===161);
  ok("Provider227 exact script",sha(data.copyFiles["copy_original38_227.py"])===p.copy_input.script_sha256);
  ok("Provider canonical preflight manifest",sha(data.copyFiles["copy_input_manifest.json"])===p.copy_input.input_manifest_sha256);
  ok("Provider canonical manifest byte-identical alias",data.copyFiles["copy_input_manifest.json"]===data.copyFiles["input_manifest.json"]);
  ok("Unchanged historical provider authority",n["run_raw_target.py"].includes('COPY_CORE_SHA = "cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a"'));
  ok("Exact provider receipt count",n["run_raw_target.py"].includes('copied["copied_pairs"] == 227')&&n["run_raw_target.py"].includes('len(origins) == 227'));
  ok("Exact provider member manifest",n["run_raw_target.py"].includes('"selected227_members.json"')&&n["run_raw_target.py"].includes('"selected227_manifest_sha256"'));
  ok("No guard/resource changes",p.resources.guards_changed===false&&equal(p.resources,old.resources));
  ok("All49 prior workflow identities preserved in proposed base",data.inventory.files.length===49&&new Set(data.inventory.files.map(x=>x.path)).size===49&&data.inventory.parent_commit==="f66194040750e539729e6785cd611e7833c0557f");
  ok("No workflow/ref activation in preparation",data.delta.execution.ref_changes===0&&data.delta.execution.workflow_activation===0);
  return {schema:"p196-native611-control-delta-data-checks/v1",status:"PASS_STATIC_CHANGED_BINDINGS",checks,check_count:checks.length,old_data_validator_reexecuted:false,compiler_calls:0,checker_calls:0,python_imports:0,original_logs_reacquired:0,workflow_activation:false};
}

function validateNative611FinalBindings(data, integrity) {
  const checks=[];const ok=(name,value)=>{checks.push({name,pass:!!value});if(!value)throw new Error(name);};
  const sha=integrity.sha256,bytes=s=>integrity.utf8(s).length,git=s=>integrity.gitBlobOfText(s,integrity.utf8);
  const f=data.files,manifest=JSON.parse(f["controls_manifest.json"]),workflow=f["workflow.yml.txt"];
  for(const r of manifest.files)ok("Execution input: "+r.path,typeof f[r.path]==="string"&&sha(f[r.path])===r.sha256&&bytes(f[r.path])===r.bytes&&git(f[r.path])===r.git_blob);
  ok("Twenty-one exact execution inputs",manifest.files.length===21);
  const copyManifest=JSON.parse(data.copyFiles["copy_input_manifest.json"]);
  for(const r of copyManifest.files)ok("Sibling executable input: "+r.path,sha(data.copyFiles[r.path])===r.sha256&&bytes(data.copyFiles[r.path])===r.bytes&&git(data.copyFiles[r.path])===r.git_blob);
  for(const r of data.copyAttachment.files)ok("Exact current sibling attachment: "+r.path,sha(data.copyFiles[r.path])===r.sha256&&bytes(data.copyFiles[r.path])===r.bytes&&git(data.copyFiles[r.path])===r.git_blob);
  ok("All nineteen provider files attached",data.copyAttachment.files.length===19);
  ok("Manifest pin in workflow",workflow.includes("--manifest-sha "+sha(f["controls_manifest.json"])));
  ok("Fixed provider manifest in plan and manifest",sha(data.copyFiles["copy_input_manifest.json"])===data.plan.copy_input.input_manifest_sha256&&manifest.copy_input_manifest_sha256===data.plan.copy_input.input_manifest_sha256);
  let inverse=workflow;
  for(const d of [...data.workflowDelta].reverse()){ok("Workflow exact successor count: "+d.to,inverse.split(d.to).length-1===d.occurrences);inverse=inverse.split(d.to).join(d.from);}
  ok("Whole successful610 workflow inverse",inverse===data.baseline["workflow.yml.txt"]);
  ok("Only eight workflow substitution groups",data.workflowDelta.length===8);
  ok("Exact new push branch and job guard",workflow.includes("      - "+data.plan.activation_branch+"\n")&&workflow.includes("github.ref == 'refs/heads/"+data.plan.activation_branch+"'"));
  ok("Attempt1 and no cancellation retained",workflow.includes("github.run_attempt == 1")&&workflow.includes("cancel-in-progress: false"));
  ok("Read-only action/contents permissions",workflow.includes("permissions:\n  contents: read\n  actions: read"));
  ok("Exact triggering commit checkout",workflow.includes("ref: $"+"{{ github.sha }}")&&workflow.includes("persist-credentials: false")&&workflow.includes("fetch-depth: 1"));
  ok("Exact current controls sparse checkout",workflow.includes("            "+data.prefix+"\n"));
  ok("Exact current sibling sparse checkout",workflow.includes("            "+data.copyPrefix+"\n"));
  ok("Actual copy227 executable",workflow.includes('python3 -I "$packet/copy_original38_227.py"'));
  for(const name of ["p196_native611_preflight",data.plan.paths.copy_work_child,data.plan.paths.runtime_work_child,data.plan.paths.new_target_work_child])ok("New evidence path retained: "+name,workflow.includes("$"+"{{ runner.temp }}/"+name));
  ok("Always-run retention retained",workflow.includes("        if: always()\n")&&workflow.includes("include-hidden-files: true")&&workflow.includes("retention-days: 90"));
  ok("Pinned checkout/upload action identities",JSON.stringify([...workflow.matchAll(/uses: (.+)/g)].map(x=>x[1]))===JSON.stringify([...data.baseline["workflow.yml.txt"].matchAll(/uses: (.+)/g)].map(x=>x[1])));
  ok("Historical source-path erratum is explicit",JSON.parse(f["source_metadata_erratum.json"]).actual_immutable_path==="history/RootEightPhaseFiftyFourTrailingRaw_initial34ec.lean");
  ok("Source and provider full Root peers are included",JSON.parse(f["adopted_peers/raw_root_extraction_peer.json"]).subject.source_sha256===data.plan.target.source_sha256&&JSON.parse(f["adopted_peers/copy227_root_peer.json"]).provider_script.sha256===data.plan.copy_input.script_sha256);
  ok("No active workflow file in the controls packet",Object.keys(f).every(x=>!x.startsWith(".github/")));
  return {checks,check_count:checks.length,status:"PASS_EXACT_EXECUTION_AND_ATTACHMENT_BINDINGS",native_actions:0};
}
