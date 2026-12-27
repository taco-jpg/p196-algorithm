function verifyFourteenthEqualities51Gate({files,rows},H){
 const checks=[],check=(id,ok)=>checks.push({id,passed:!!ok}),eq=(id,a,b)=>check(id,H.canon(a)===H.canon(b));
 const J=n=>JSON.parse(files[n]),F=H.fingerprint,idx=Object.fromEntries(rows.map(r=>[r.path,r]));
 const pins=J("gate_pins.json"),req=J("CONTROL_REVIEW_REQUIREMENTS.json"),old=J("prior/thirteenth49_actual/gate_pins.json");
 const prefix="prior/thirteenth49_actual/",scope={accepted_inputs:51,new_modules:1,new_endpoints:1,native_stages:3};
 const module="P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenFourteenthSupport";
 const oldModules=["P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenThirteenthSupport","P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenFourteenExclusion"];
 eq("scope",pins.new_scope,scope);check("disabled",pins.enabled===false);
 check("schema",pins.schema==="p196-r64-eight18-fourteenth-equalities-native-v1");
 check("fresh-route",pins.proposed_branch==="research/f86-eight18-fourteenth-equalities-native-20261225"&&pins.proposed_workflow===".github/workflows/research-f86-eight18-fourteenth-equalities-native-20261225.yml");
 check("one-target",pins.targets.length===1&&pins.targets[0].module===module);
 eq("limits-unchanged",pins.limits,old.limits);eq("runtime-unchanged",pins.runtime,old.runtime);
 eq("limits-exact",pins.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864});
 check("old49-active-original",old.enabled===true&&old.new_scope.accepted_inputs===49&&old.new_scope.new_modules===3&&old.new_scope.native_stages===9);
 check("old49-pins-exact",F(files[prefix+"gate_pins.json"]).sha256==="48fbb585a0888dc1c5dfc043e671e1566d6419bff8146113dd632aeddf0844c4");
 check("old49-controls-exact",F(files[prefix+"INDEPENDENT_CONTROL_REVIEW.json"]).sha256==="fc6ade57e60d697762f7c228abfec7c32cc27e74a6083c3c129e2faafaf65aba");
 const priorReview=J(prefix+"INDEPENDENT_CONTROL_REVIEW.json");
 check("old49-controls-status",priorReview.schema===1&&priorReview.status==="PASS_EIGHT18_THIRTEENTH_REFLEXIVITY49_SOURCE_CONTROL_REVIEW_INACTIVE"&&priorReview.candidate.commit==="0b3f70cd30611feebc0c46d4087a420eecefcc9c");
 eq("old49-control-scope",priorReview.approved_scope,old.new_scope);eq("old49-control-limits",priorReview.approved_limits,old.limits);
 eq("old49-control-descriptor",old.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:F(files[prefix+"INDEPENDENT_CONTROL_REVIEW.json"]).sha256});
 eq("old49-immutable-approval",priorReview.approved_immutable_input_sha256,Object.fromEntries(Object.entries(old.files).filter(([n])=>n!=="INDEPENDENT_CONTROL_REVIEW.json")));
 eq("old49-code-approval",priorReview.approved_code_sha256,Object.fromEntries(req.approved_code_files.map(n=>[n,old.files[n]])));
 check("all-current-paths-unique",rows.length===new Set(rows.map(r=>r.path)).size);
 eq("all-pinned-paths",Object.keys(pins.files).sort(),rows.map(r=>r.path).filter(n=>n!=="gate_pins.json").sort());
 const map=J("BODY_BINDINGS.json"),mapIdx=Object.fromEntries(map.files.map(r=>[r.path,r]));
 eq("body-map-exclusions",map.exclusions,["SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"]);
 eq("body-map-paths",Object.keys(mapIdx).sort(),rows.filter(r=>!map.exclusions.includes(r.path)).map(r=>r.path).sort());
 for(const r of rows){
  check("row-mode:"+r.path,r.mode==="100644");
  check("row-path:"+r.path,!!r.path&&!r.path.startsWith("/")&&!r.path.split("/").some(n=>!n||n==="."||n==="..")&&!r.path.includes("TRANSFER_PRIVATE.json"));
  check("row-identities:"+r.path,/^[0-9a-f]{40}$/.test(r.git_blob_sha1)&&/^[0-9a-f]{64}$/.test(r.sha256)&&Number.isInteger(r.bytes)&&r.bytes>=0);
  if(r.path!=="gate_pins.json")check("row-pin:"+r.path,pins.files[r.path]===r.sha256);
  if(!map.exclusions.includes(r.path))eq("row-map:"+r.path,mapIdx[r.path],r);
 }
 for(const n of Object.keys(files).sort()){
  const f=F(files[n]);check("whole-body:"+n,!!idx[n]&&Object.keys(f).every(k=>f[k]===idx[n][k]));
 }
 const baseline=J("ACTUAL49_BASELINE_ROWS.json"),preserve=J("ACTUAL49_BASELINE_PRESERVATION.json");
 check("baseline3152",baseline.length===3152&&preserve.baseline_file_count===3152&&preserve.files.length===3152);
 check("baseline-tree",H.buildGitTree(baseline,H).sha==="2d7618288a95c8794b1704d5a16da1e614f348fe");
 check("baseline-commit",preserve.baseline_commit==="0fc34613ca3976f04d8abe8151bc84bba21d8288");
 const expectedOld={...old.files,"gate_pins.json":F(files[prefix+"gate_pins.json"]).sha256},bidx=Object.fromEntries(baseline.map(r=>[r.path,r]));
 for(const p of preserve.files){
  const original=bidx[p.original_path],current=idx[p.current_path];
  check("original3152-pin:"+p.original_path,!!original&&expectedOld[p.original_path]===original.sha256);
  check("original3152-bytes:"+p.original_path,!!original&&!!current&&["mode","bytes","sha256","git_blob_sha1"].every(k=>original[k]===p[k]&&p[k]===current[k]));
  check("original3152-route:"+p.original_path,p.current_path===p.original_path||p.current_path===prefix+p.original_path);
 }
 const old48=J("ACTUAL_ALIAS48_BASELINE_PRESERVATION.json");
 for(const p of old48.files)check("historical-alias48-still-exact:"+p.original_path,!!idx[p.current_path]&&idx[p.current_path].sha256===p.sha256&&idx[p.current_path].git_blob_sha1===p.git_blob_sha1);
 for(const [name,expected] of Object.entries(priorReview.approved_code_sha256))if(name!=="run_gate.py")check("unchanged-runtime-code:"+name,pins.files[name]===expected);
 const forwardInverse=(file,oldFile,newFile)=>{
  const d=J(file);let f=files[oldFile],b=files[newFile];
  for(const [i,g]of d.groups.entries()){check(file+":forward-count:"+i,f.split(g.before).length-1===g.occurrences);f=f.split(g.before).join(g.after);}
  eq(file+":whole-forward",f,files[newFile]);
  for(const [i,g]of [...d.groups].reverse().entries()){check(file+":inverse-count:"+i,b.split(g.after).length-1===g.occurrences);b=b.split(g.after).join(g.before);}
  eq(file+":whole-inverse",b,files[oldFile]);
 };
 forwardInverse("EQUALITIES_CONTROLLER_DELTA.json",prefix+"run_gate.py","run_gate.py");
 forwardInverse("EQUALITIES_WORKFLOW_DELTA.json",prefix+"WORKFLOW.yml","WORKFLOW.yml");
 const config=J("EQUALITIES_CONFIG_DELTA.json"),withoutFiles=p=>Object.fromEntries(Object.entries(p).filter(([k])=>k!=="files"));
 eq("config-before",config.before,withoutFiles(old));eq("config-after",config.after,withoutFiles(pins));
 const back=JSON.parse(JSON.stringify(config.after));for(const g of config.groups){if(g.before_present)back[g.field]=g.before;else delete back[g.field];}
 eq("config-whole-inverse",back,config.before);
 const native=s=>s.slice(s.indexOf("        def stage("),s.indexOf('        need(len(record["targets"])',s.indexOf("        def stage(")));
 eq("native-unit-unchanged",native(files["run_gate.py"]),native(files[prefix+"run_gate.py"]));
 check("native3921",F(native(files["run_gate.py"])).bytes===3921&&F(native(files["run_gate.py"])).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 const review=J("INDEPENDENT_CONTROL_REVIEW.json");
 check("pending-current-controls",review.status==="PENDING_INDEPENDENT_CURRENT_CONTROL_REVIEW"&&review.approved_scope===null&&review.author_is_not_approver===true);
 eq("review-two-key-descriptor",pins.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:pins.files["INDEPENDENT_CONTROL_REVIEW.json"]});
 check("review-required-status",req.required_approval_status==="PASS_EIGHT18_FOURTEENTH_EQUALITIES51_SOURCE_CONTROL_REVIEW_INACTIVE");
 eq("review-expected-scope",req.scope,scope);check("review-code18",req.approved_code_files.length===18);
 eq("current18-code-hashes",req.approved_code_sha256,Object.fromEntries(req.approved_code_files.map(n=>[n,pins.files[n]])));
 check("review-counts",req.current_file_count===rows.length&&req.pin_count===rows.length-1&&req.immutable_approval_count===rows.length-2);
 const claim=J("ACTUAL_NATIVE_CLAIM.json");
 check("claim-task-owner-fence",claim.task.taskId==="p196-r64-eight18-fourteenth-equalities-native-51-1-1"&&claim.task.agentNumber===64&&claim.task.owner==="bowen"&&claim.task.fence===pins.native_task_fence&&claim.task.fence===2);
 check("claim-issued-snapshot",claim.task.status==="active"&&claim.task.resultEventId===null&&claim.task.expiresAt-claim.task.updatedAt===900000&&claim.snapshot_not_live_lease_assertion===true);
 check("claim-no-activation-delegation",claim.native_authorization===false&&claim.activation_delegated===false);
 const admission=J("accepted_prefix/ROOT_NATIVE_ACCEPTANCE.json"),com=J("PREFIX_ACCEPTED_COMPONENTS.json"),adapter=J("PREFIX_PROVIDER_ADAPTER.json");
 check("admission-exact",F(files["accepted_prefix/ROOT_NATIVE_ACCEPTANCE.json"]).bytes===87852&&F(files["accepted_prefix/ROOT_NATIVE_ACCEPTANCE.json"]).sha256==="3a335e83200fe47c60101f9b57fd002da42e9d5cba265079b4c8160bb7021b85");
 check("genuine-admission-status",admission.schema===1&&admission.status==="GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION"&&admission.root_owner===64&&admission.P196==="UNDECIDED");
 check("scoped49-to51",admission.accepted_inputs_before===49&&admission.accepted_modules===2&&admission.accepted_endpoints===2&&admission.branch_closure_count_after===51&&admission.global_union_count_claimed===false);
 check("admission16330",admission.root_data_review.checks===16330&&admission.root_data_review.root_actual_reproduction_exact===true&&admission.root_data_review.native_execution_by_verifier===0);
 eq("complete-admission-copy",com.root_acceptance,admission);
 check("original-budget-qualification",admission.original_run.log_attempts===0&&admission.original_run.artifact_attempts===1&&admission.original_run.artifact_closed===true&&admission.original_selected_custody.full_carriers_in_this_Git_commit===false);
 const origin="actual49_attempt/selected_originals/r64-eight18-thirteenth-reflexivity-native/",run=J(origin+"evidence/run.json");
 check("original-run-exact",F(files[origin+"evidence/run.json"]).sha256==="62acc09a4e74e0b29293951d8113a28f76550d6cff70ff812d51a30a65608987");
 check("failed49-aggregate-preserved",run.status==="failed"&&run.source_commit==="0fc34613ca3976f04d8abe8151bc84bba21d8288"&&run.stages.length===7&&run.targets.length===2&&run.native_launch_attempts===7&&run.native_processes_started===7);
 eq("original-runtime",run.runtime,pins.runtime);check("failed-next-no-admission",admission.failed_next.object===null&&!admission.failed_next.replay_attempted&&!admission.failed_next.imported_audit_attempted&&admission.failed_next.module===module);
 const oldManifest=J(prefix+"accepted_imports.json"),manifest=J("accepted_imports.json");
 check("restore51-only",manifest.imports.length===51&&manifest.enabled===true);
 eq("original49-records-complete",manifest.imports.slice(0,49),oldManifest.imports);eq("original49-providers",manifest.providers,oldManifest.providers);
 const objectMap={};
 for(const [i,c]of com.components.entries()){
  const t=admission.targets[i],raw=c.raw_source_record,row=c.row,name=t.module;
  check("prefix-name:"+i,name===oldModules[i]&&name!==module);
  eq("prefix-target-original:"+i,raw.original_target_record,t);eq("prefix-raw-source:"+i,raw.source,t.source);eq("prefix-raw-object:"+i,raw.object,t.object);
  eq("prefix-source-imports:"+i,row.imports,t.source_imports);
  const expected={...raw,source:{...raw.source,git_blob:raw.source.git_blob_sha1,original_mode:raw.source.original_permission_mode},object:{...raw.object,git_blob:raw.object.git_blob_sha1,original_mode:raw.object.original_permission_mode}};
  eq("prefix-documented-provider-aliases:"+i,row,expected);eq("prefix-resolver-row:"+i,manifest.imports[49+i],row);
  eq("prefix-adapter:"+i,adapter.records[i],{original_record:raw,operative_record:row});
  check("prefix-original-nulls:"+i,raw.trace_sha256===null&&raw.canonical_replay_key===null&&t.trace_sha256===null&&t.canonical_replay_key===null);
  for(const role of ["source","audit","object"]){
   const spec=t[role],p=c.product_files[role];
   check("prefix-identity:"+i+":"+role,!!idx[p]&&["bytes","sha256","git_blob_sha1","mode"].every(k=>idx[p][k]===spec[k]));
   check("prefix-provider-modes:"+i+":"+role,spec.kind==="repository_file"&&spec.repository==="taco-jpg/p196-algorithm"&&spec.commit==="e00231b31c77f954b165b01433c7efeaf93e563e"&&spec.original_zip_mode===33188&&spec.original_permission_mode===420&&spec.mode==="100644");
  }
  const src=files[c.product_files.source],aud=files[c.product_files.audit],marker="theorem "+t.endpoints[0].split(".").at(-1);
  eq("prefix-complete-source-type:"+i,src.split(marker)[1].split(" := by")[0],t.complete_source_type);
  eq("prefix-complete-literal-audit:"+i,aud.split("\nexample")[1].split(" :=")[0],t.complete_literal_audit_type);
  check("prefix17-14-five:"+i,t.original_binders===17&&t.original_premises===14&&t.conclusion_implications===5&&t.additional_public_premises===0);
  eq("prefix-source-native-sameobject:"+i,run.targets[i].object_sha256,t.object.sha256);
  eq("prefix-three-stages:"+i,t.stages,run.stages.slice(i*3,i*3+3));
  objectMap[name.replaceAll(".","/")+".olean"]=t.object.sha256;
 }
 for(const [i,s]of run.stages.entries()){
  const pc=s.postcheck,lp=origin+"evidence/"+s.log;
  check("original-stage-log:"+i,F(files[lp]).sha256===s.log_sha256);
  check("original-stage-status:"+i,s.returncode===(i<6?0:1)&&s.status===(i<6?"passed":"failed"));
  check("original49-preservation:"+i,pc.status==="passed"&&pc.accepted_import_count===49&&pc.actual_link_count===49&&pc.failures.length===0&&pc.mode_failures.length===0&&pc.restored_objects.count===49);
  eq("original-cumulative-objects:"+i,pc.new_object_hashes,i<3?Object.fromEntries(Object.entries(objectMap).slice(0,1)):objectMap);
  check("original-runtime5151:"+i,pc.runtime.status==="passed"&&pc.runtime.actual_entries===5151&&pc.runtime.declared_records===5145&&pc.runtime.missing.length===0&&pc.runtime.extra.length===0&&pc.runtime.changed.length===0&&pc.runtime.expected_records_sha256===pc.runtime.actual_records_sha256);
  if(i<6)eq("original-exact-command:"+i,Object.fromEntries(Object.keys(admission.exact_native_commands[i]).map(k=>[k,s[k]])),admission.exact_native_commands[i]);
 }
 eq("original49-snapshot",run.accepted_import_snapshot,Object.fromEntries(oldManifest.imports.map(r=>[r.module.replaceAll(".","/")+".olean",r.object.sha256])));
 const closure=J("EXACT_SOURCE_CLOSURE.json"),graph=closure.graph;
 eq("accepted51-graph",closure.accepted_graph,Object.fromEntries(manifest.imports.map(r=>[r.module,r.imports])));
 eq("target1-graph",closure.target_graph,{[module]:pins.targets[0].source_imports});
 eq("same52-fullgraph",graph,{...closure.accepted_graph,...closure.target_graph});
 check("52-88-5-closure",Object.keys(graph).length===52&&Object.values(graph).flat().filter(n=>n.startsWith("P196.")).length===88&&Object.values(graph).flat().filter(n=>n==="Std").length===5);
 const reached=new Set(),active=new Set();let graphOK=true;function visit(n){if(n==="Std")return;if(!graph[n]||active.has(n)){graphOK=false;return;}if(reached.has(n))return;active.add(n);for(const d of graph[n])visit(d);active.delete(n);reached.add(n);}visit(module);
 check("complete-acyclic-reachable-closure",graphOK&&reached.size===52);
 const t=pins.targets[0],auth=pins.source_authorities[module],sr=J(auth.file),pub=J(auth.public_file),ep=J("ENDPOINTS.json").endpoints[0];
 check("genuine-current-source-review",F(files[auth.file]).bytes===35311&&F(files[auth.file]).sha256==="7fa37bf624acc33dd5127e846e4f956edfa22243cdf1413d1364d6d9611ca4fe");
 check("current4c-status-schema",sr.schema===1&&sr.status==="PASS_UNCOMPILED"&&sr.candidate.commit==="8e3e37b5dac881c40c34d7fa38b398f17c3b6fc7"&&sr.native_acceptance===false&&sr.static_verification.check_count===448);
 eq("current-source-scope",sr.current_source_scope,{accepted_inputs:51,pending_inputs:0,new_modules:1,endpoints:1,prospective_native_stages:3});
 eq("source1-1-scope",sr.exact_source_scope,{new_modules:1,endpoints:1});
 check("current-source-pins",F(files[t.source_file]).bytes===77775&&F(files[t.source_file]).sha256==="d5ed2580d0b82318811dcabe5a0dabbc65529d5103263541a77dc2244a3f7c11");
 check("current-audit-exact",F(files[t.audit_file]).bytes===8441&&F(files[t.audit_file]).sha256==="fe9e41f472f8b608ff4074d6d61aad2a512fe9d32c2aef21455dfe10b7fa6fe9");
 const sourceType=files[t.source_file].split("theorem "+sr.endpoint.split(".").at(-1))[1].split(" := by")[0],auditType=files[t.audit_file].split("\nexample")[1].split(" :=")[0];
 eq("full-original-source-type",sourceType,sr.complete_source_type);eq("full-literal-audit-type",auditType,sr.complete_literal_audit_type);
 eq("full-endpoint-source-type",ep.literal_type,sourceType);eq("full-endpoint-audit-type",ep.audit_literal_type,auditType);
 eq("public-source-type",pub.complete_source_type,sourceType);eq("public-audit-type",pub.complete_literal_audit_type,auditType);
 check("one-initial-LF",sourceType.startsWith("\n")&&!sourceType.startsWith("\n\n")&&auditType.startsWith("\n")&&!auditType.startsWith("\n\n"));
 check("original17-14-five-preserved",sr.original_binders===17&&sr.original_premises===14&&sr.conclusion_implications===5&&ep.original_binders===17&&ep.original_premises===14&&ep.conclusion_implications===5);
 check("new-operative-source-in-graft",t.source_file==="current_source/sources/OuterElevenTenEightEighteenFourteenthSupport.lean.txt"&&t.audit_file==="current_source/audits/OuterElevenTenEightEighteenFourteenthSupport.lean.txt");
 check("failed-original-source-still-top",idx["sources/OuterElevenTenEightEighteenFourteenthSupport.lean.txt"].sha256==="ebce775b1b8fbd5e5d72fc9c9db964dd2069e92299d91ab8fc7e20ac8ddabf46");
 eq("genuine-admission-source-boundary",sr.current_accepted_boundary,J("CURRENT_NATIVE_ADMISSION_BINDING.json"));
 check("source-current51-admission",sr.current_accepted_boundary.commit==="80cb2942d676005f5e678a35b413d922b9d90b7a");
 for(const [mapName,graftName,p,sha,count]of [
 ["CURRENT_EQUALITIES_SOURCE_BINDINGS.json","CURRENT_EQUALITIES_SOURCE_GRAFT.json","current_source/","394ae54b1a6560c4b22ff09f00e40ad54376674e",11],
 ["CURRENT_EQUALITIES_REVIEW_BINDINGS.json","CURRENT_EQUALITIES_REVIEW_GRAFT.json","current_review/","4f247a94c1585374764e2f86e7b2ae9850bf2f3e",20],
 ["ACTUAL49_ATTEMPT_BODY_BINDINGS.json","ACTUAL49_ATTEMPT_GRAFT.json","actual49_attempt/","1e9e1f03a5a28ccf502d8983eff2729aad70a187",38],
 ["PREFIX_ADMISSION_BODY_BINDINGS.json","PREFIX_ADMISSION_GRAFT.json","accepted_prefix/","2348f6bf84c5c35183315dfc9d346c3f3993ec88",4]]){
  const mp=J(mapName),g=J(graftName);check("graft-tree:"+p,mp.rows.length===count&&g.files===count&&H.buildGitTree(mp.rows,H).sha===sha&&g.packet_tree===sha);
  eq("graft-pathset:"+p,rows.filter(r=>r.path.startsWith(p)).map(r=>r.path.slice(p.length)).sort(),mp.rows.map(r=>r.path).sort());
  for(const r of mp.rows)check("graft-row:"+p+r.path,!!idx[p+r.path]&&["mode","bytes","sha256","git_blob_sha1"].every(k=>idx[p+r.path][k]===r[k]));
 }
 const wb=files["WORKFLOW.yml"],cb=files["run_gate.py"],projection=J("EQUALITIES_PROJECTION_CONTRACT.json");
 check("only9-projection",Object.keys(projection.paths).length===9);
 check("sealed-before-projection",wb.indexOf("with zipfile.ZipFile(out")<wb.indexOf("text_targets=")&&wb.includes("16*1024*1024"));
 check("single-native-module",cb.includes('len(record["targets"]) == 1 and len(record["stages"]) == 3')&&cb.includes('record["native_processes_started"] == 3 and record["native_launch_attempts"] == 3'));
 check("unchanged-allowed3-axiom-gate",cb.includes('axioms = ["propext", "Classical.choice", "Quot.sound"]')&&cb.includes('helper.parse_axioms(log.read_text(), target)'));
 check("prospective-no-version-probe",cb.includes('runtime=runtime, version_probes=0'));
 check("cache-preseed-two-originals",wb.includes("PREFIX_ROWS = json.loads(")&&wb.includes('matches[0][0] == 49 + offset')&&wb.includes('"new_provider_requests": 0'));
 check("strict-root-fence2-snapshot",cb.includes('claim["fence"] == pins.get("native_task_fence") == 2'));
 const failed=checks.filter(c=>!c.passed);
 return {schema:1,status:failed.length?"FAIL_FOURTEENTH_EQUALITIES51_AUTHOR_DATA":"PASS_FOURTEENTH_EQUALITIES51_AUTHOR_DATA",check_count:checks.length,checks,failed,scope,qualification:"Pure DATA only; inherited bodies use actual Git identities and genuine prior approval. No prospective Python/controller/helper/AST/Lean/model execution.",execution:{controller:0,helper:0,Python_AST:0,Lean:0,model:0,original_endpoint:0,ref:0}};
}
