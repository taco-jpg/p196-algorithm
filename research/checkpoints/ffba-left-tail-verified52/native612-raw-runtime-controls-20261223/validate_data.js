
function validateNative612(data,H) {
 const checks=[],ok=(name,value)=>{checks.push({name,pass:!!value});if(!value)throw Error(name)};
 const sha=H.sha256,bytes=s=>H.utf8(s).length,git=s=>H.gitBlobOfText(s,H.utf8),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const f=data.files,o=data.baseline,p=data.plan,old=data.oldPlan,d=data.delta;
 for(const r of d.unchanged_files)ok("Unchanged successful611 file "+r.path,f[r.path]===o[r.path]&&sha(f[r.path])===r.sha256&&git(f[r.path])===r.git_blob);
 for(const k of d.unchanged_fields)ok("Unchanged plan protection "+k,eq(p[k],old[k]));
 for(const [name,path] of [["harness","run_raw_target.py"],["runtime_wrapper","restore_runtime36.py"],["workflow","workflow.yml.txt"]]){
  let a=o[path],b=f[path];
  for(const r of d[name].replacements){ok(name+" forward exact count "+r.from,a.split(r.from).length-1===r.occurrences);a=a.split(r.from).join(r.to)}
  for(const r of [...d[name].replacements].reverse()){ok(name+" inverse exact count "+r.to,b.split(r.to).length-1===r.occurrences);b=b.split(r.to).join(r.from)}
  ok(name+" whole forward equality",a===f[path]);ok(name+" whole inverse equality",b===o[path]);
 }
 const a=o["target_plan.json"].split("\n"),b=f["target_plan.json"].split("\n");
 for(const h of [...d.plan.hunks].reverse()){a.splice(h.old_start,h.old_lines.length,...h.new_lines);b.splice(h.new_start,h.new_lines.length,...h.old_lines)}
 ok("Complete plan forward",a.join("\n")===f["target_plan.json"]);ok("Complete plan inverse",b.join("\n")===o["target_plan.json"]);
 ok("Exact plan embedded pin",f["run_raw_target.py"].includes('PLAN_SHA = "'+sha(f["target_plan.json"])+'"'));
 ok("Current611 full core",sha(f["core611.json"])===p.authority.core_sha256&&data.core.accepted_count===611&&data.core.pairs.length===611);
 ok("Exact original611 authority receipt",sha(f["adopted_authority/native611_acceptance.json"])===p.authority.original611_acceptance_sha256);
 ok("Full independent source peer",sha(f[p.target.source_review.path])===p.target.source_review.sha256);
 ok("New source exact bytes",sha(f[p.target.source_file])===p.target.source_sha256&&bytes(f[p.target.source_file])===p.target.source_bytes&&git(f[p.target.source_file])===p.target.source_git_blob);
 ok("Same two direct imports",eq([...f[p.target.source_file].matchAll(/^import (.+)$/gm)].map(m=>m[1]),p.target.direct_imports)&&eq(p.target.direct_imports,old.target.direct_imports));
 ok("Four exact audit names",eq([...f[p.target.source_file].matchAll(/^#print axioms (.+)$/gm)].map(m=>"UniformCapLeftTailDynamics.PhaseFiftyTwoSeventeenLocalControl."+m[1]),p.target.expected_audits)&&p.target.expected_audits.length===4);
 ok("Exact current closure text",sha(f["accepted11_closure.json"])===p.authority.closure_sha256&&git(f["accepted11_closure.json"])===p.authority.closure_git_blob);
 ok("All eleven prior tuples literally unchanged",eq(data.closure.pairs,JSON.parse(o["accepted11_closure.json"]).pairs));
 const catalog=new Map(data.core.pairs.map((q,i)=>[q.module,{q,ordinal:i+1}]));
 ok("New target absent from accepted611",!catalog.has(p.target.module));
 const seen=new Set();function visit(m){if(!m.startsWith("P196.")||seen.has(m))return;const r=catalog.get(m);if(!r)throw Error("unaccepted "+m);r.q.imports.forEach(visit);seen.add(m)}
 p.target.direct_imports.forEach(visit);ok("Exact minimal11 transitive closure",eq([...seen].sort(),data.closure.pairs.map(q=>q.module).sort())&&seen.size===11);
 for(const q of data.closure.pairs){
  const v=catalog.get(q.module),s=data.copySpec.pairs.find(x=>x.module===q.module);
  ok("Current611 tuple "+q.module,v.ordinal===q.accepted_ordinal&&eq(v.q.imports,q.imports)&&v.q.source_sha256===q.source_sha256&&v.q.object_sha256===q.object_sha256);
  ok("Same retained provider tuple "+q.module,!!s&&eq(s.imports,q.imports)&&s.source_sha256===q.source_sha256&&s.object_sha256===q.object_sha256);
 }
 ok("No earlier raw object imported",data.closure.maximum_ordinal===161);
 for(const r of data.copyAttachment.files)ok("Actual unchanged sibling "+r.path,sha(data.copyFiles[r.path])===r.sha256&&bytes(data.copyFiles[r.path])===r.bytes&&git(data.copyFiles[r.path])===r.git_blob&&data.copyCurrentPaths.some(x=>x.path===r.path&&x.git_blob===r.git_blob&&x.bytes===r.bytes));
 ok("All nineteen current provider files",data.copyAttachment.files.length===19&&Object.keys(data.copyFiles).length===19);
 ok("Historical607 provider authority unchanged",f["run_raw_target.py"].includes('COPY_CORE_SHA = "cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a"'));
 ok("Provider manifest canonical alias unchanged",data.copyFiles["copy_input_manifest.json"]===data.copyFiles["input_manifest.json"]&&sha(data.copyFiles["copy_input_manifest.json"])===p.copy_input.input_manifest_sha256);
 ok("Provider count and origin checks unchanged",f["run_raw_target.py"].includes('copied["copied_pairs"] == 227')&&f["run_raw_target.py"].includes('len(origins) == 227'));
 const manifest=JSON.parse(f["controls_manifest.json"]);
 for(const r of manifest.files)ok("Exact execution pin "+r.path,sha(f[r.path])===r.sha256&&bytes(f[r.path])===r.bytes&&git(f[r.path])===r.git_blob);
 ok("Twenty-one exact execution inputs",manifest.files.length===21);
 ok("Python AST list unchanged",eq(manifest.python_asts,JSON.parse(o["controls_manifest.json"]).python_asts));
 const w=f["workflow.yml.txt"];
 ok("Manifest hash in workflow",w.includes("--manifest-sha "+sha(f["controls_manifest.json"])));
 ok("New literal branch and job guard",w.includes("      - "+p.activation_branch+"\n")&&w.includes("github.ref == 'refs/heads/"+p.activation_branch+"'"));
 ok("First attempt only and noncancelling",w.includes("github.run_attempt == 1")&&w.includes("cancel-in-progress: false"));
 ok("Read-only permissions retained",w.includes("permissions:\n  contents: read\n  actions: read"));
 ok("Triggering commit checkout retained",w.includes("ref: $"+"{{ github.sha }}")&&w.includes("persist-credentials: false")&&w.includes("fetch-depth: 1"));
 ok("New controls sparse path",w.includes("            "+data.prefix+"\n"));
 ok("Same provider sparse path",w.includes("            "+data.copyPrefix+"\n"));
 ok("Same copy executable",w.includes('python3 -I "$packet/copy_original38_227.py"'));
 for(const name of ["p196_native612_preflight",p.paths.copy_work_child,p.paths.runtime_work_child,p.paths.new_target_work_child])ok("Fresh evidence path retained "+name,w.includes("$"+"{{ runner.temp }}/"+name));
 ok("Always-run complete retention",w.includes("        if: always()\n")&&w.includes("include-hidden-files: true")&&w.includes("retention-days: 90"));
 ok("Pinned action identities unchanged",eq([...w.matchAll(/uses: (.+)/g)].map(x=>x[1]),[...o["workflow.yml.txt"].matchAll(/uses: (.+)/g)].map(x=>x[1])));
 ok("All50 inherited workflow identities bound",data.inventory.files.length===50&&new Set(data.inventory.files.map(x=>x.path)).size===50);
 for(const r of data.oldInventory.files)ok("Old workflow literal "+r.path,data.inventory.files.some(x=>eq(x,r)));
 ok("Successful611 active workflow is exact reviewed template",data.inventory.files.some(x=>x.path===".github/workflows/ffba-phase54-trailing-native611.yml"&&x.git_blob===git(o["workflow.yml.txt"])));
 ok("No active workflow file in preparation",Object.keys(f).every(x=>!x.startsWith(".github/")));
 ok("Zero native/ref/payload actions",Object.values(d.execution).every(x=>x===0));
 return{schema:"p196-native612-delta-and-current-binding-validation/v1",status:"PASS_STATIC_DELTA_AND_EXACT_BINDINGS",checks,check_count:checks.length,prior_control_validator_rerun:false,native_execution:false,python_import:false,artifact_payload:false,original_job_log_endpoint:false,ref_or_workflow_activation:false};
}
