(function validateNative648Bindings(S,H,construction=null){
 const checks=[],add=(id,pass,detail=null)=>checks.push({id,pass:!!pass,detail}),same=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const late=new Set(S.final_generated_paths),old=S.o;
 for(const [p,a]of Object.entries(old)){const route=same(S.r[p],a)?p:"history/native647_files/"+p;add("predecessor-route-"+p,same(S.r[route],a));}
 const paths=Object.keys(S.r);add("canonical-current-paths",paths.every(p=>p&&!p.startsWith("/")&&!p.includes("\\")&&p.split("/").every(x=>x&&x!=="."&&x!=="..")));
 for(const [p,t]of Object.entries(S.texts))add("full-current-text-"+p,same(S.r[p],H.id(t)));
 const m=JSON.parse(S.texts["controls_manifest.json"]),expected=paths.filter(p=>!p.startsWith("author_evidence/")&&!["controls_manifest.json","workflow.template.yml.txt","MANIFEST.json","BINDING.json"].includes(p)).sort();
 add("runtime-manifest-coverage",JSON.stringify(m.files.map(r=>r.path).sort())===JSON.stringify(expected));
 for(const r of m.files)add("runtime-pin-"+r.path,same(S.r[r.path],r));
 add("six-python-controls",JSON.stringify(m.python_asts)===JSON.stringify(["run_new_targets.py","restore_runtime36.py","validate_static.py","trusted_build.py","install_runtime36.py","historical_inventory_downloader.py"]));
 add("two-provider-python",JSON.stringify(S.provider_input_manifest.python_asts)===JSON.stringify(["copy_original647_selected346.py","historical_inventory_downloader.py"]));
 add("final-peer-bound",S.plan.providers[0].peer.status==="COMPLETE_CAP15507_INDEPENDENT_PROVIDER_PEER_ADOPTED"&&S.plan.providers[0].peer.checks_adopted_not_recounted===15507);
 const w=S.texts["workflow.template.yml.txt"];
 for(const [k,t]of Object.entries({branch:"ci/ffba-middle-fifteen-native648-20261223",repository:"github.repository == 'taco-jpg/p196-algorithm'",attempt:"github.run_attempt == 1",checkout:"actions/checkout@11d5960a326750d5838078e36cf38b85af677262",upload:"actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02",checkout_commit:"ref: ${{ github.sha }}",cancel:"cancel-in-progress: false",credentials:"persist-credentials: false",hidden:"include-hidden-files: true",retention:"retention-days: 90",compression:"compression-level: 0",manifest:"--manifest-sha "+H.id(S.texts["controls_manifest.json"]).sha256,provider:"copy_original647_selected346.py",native:"Run46 fixed new targets"}))add("workflow-"+k,w.includes(t));
 const negatives=w.split("\n").filter(l=>l.trim().startsWith("!"));
 add("only-one-exact-negative-upload",negatives.length===1&&negatives[0].trim()==="!${{ runner.temp }}/"+S.plan.upload_only_exclusions[0]);
 for(const child of [S.plan.paths.preflight_work_child,S.plan.paths.provider_work_children.original647,S.plan.paths.runtime_work_child,S.plan.paths.new_target_work_child])add("workflow-work-"+child,w.includes(child));
 add("native-command-copy-interface",w.includes("--copy647-work")&&S.texts["run_new_targets.py"].includes('"--copy647-work"')&&S.texts["restore_runtime36.py"].includes('"--copy647-work"'));
 add("workflow-no-old-active-identifiers",!/(native647|original646|copy646|Run47|fixed47|selected345|Original646)/.test(w));
 add("workflow-whole-inverse",S.workflow_delta.whole_forward_exact&&S.workflow_delta.whole_inverse_exact);
 add("catalog-whole-inverse",S.catalog_delta.whole_inverse_exact);
 add("plan-whole-inverse",S.plan_delta.whole_inverse_exact);
 for(const d of S.primary_finalization_delta.filter(x=>x.path!=="target_plan.json"))add("finalization-only-pin-"+d.path,d.edits.length===1&&d.edits[0].before.startsWith('PLAN_SHA = "')&&d.edits[0].after.startsWith('PLAN_SHA = "'));
 if(S.texts["MANIFEST.json"]&&S.texts["BINDING.json"]){
  const full=JSON.parse(S.texts["MANIFEST.json"]),binding=JSON.parse(S.texts["BINDING.json"]),payload=paths.filter(p=>!["MANIFEST.json","BINDING.json"].includes(p)).sort();
  add("full-manifest-payload-coverage",JSON.stringify(full.files.map(r=>r.path).sort())===JSON.stringify(payload));
  add("full-manifest-count",full.total_control_files===paths.length&&full.payload_file_count===payload.length);
  for(const r of full.files)add("full-manifest-pin-"+r.path,same(S.r[r.path],r));
  add("binding-manifest",same(binding.manifest,H.id(S.texts["MANIFEST.json"])));
  add("binding-payload-coverage",JSON.stringify(binding.files.map(r=>r.path).sort())===JSON.stringify(payload));
  for(const r of binding.files)add("binding-pin-"+r.path,same(S.r[r.path],r));
 }else add("late-generated-author-boundary",S.final_generated_paths.every(p=>late.has(p)));
 if(construction){
  const all=[...construction.control_files,...construction.provider_files,construction.workflow],dest=new Set();
  for(const row of all){add("construction-mode-"+row.destination,row.mode==="100644"&&row.type==="blob"&&!dest.has(row.destination));dest.add(row.destination);}
  add("construction-control-count",construction.control_files.length===paths.length);
  for(const row of construction.control_files)add("construction-control-pin-"+row.relative_path,same(S.r[row.relative_path],row));
  add("construction-current-workflow",same(construction.workflow,H.id(w)));
  add("construction-frozen-base",construction.base_commit===S.base.base_commit&&construction.base_tree===S.base.base_tree);
  add("construction-only-one-new-workflow",construction.workflow.destination===S.base.workflow&&construction.inherited_workflows===71&&construction.prospective_workflows===72);
 }
 return {schema:"p196-native648-final-binding-validation/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),rows:checks,executions:{Python:0,Lean:0,checker:0,provider:0,original_endpoint:0,candidate:0,ref:0}};
})
