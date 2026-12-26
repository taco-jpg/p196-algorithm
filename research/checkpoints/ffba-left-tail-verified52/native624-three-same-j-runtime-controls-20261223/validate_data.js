function validatePrepared624(C,P,H) {
 const checks=[],failures=[],ok=(name,v)=>{checks.push({name,pass:!!v});if(!v)failures.push(name);};
 const canonical=v=>Array.isArray(v)?v.map(canonical):(v!==null&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v);
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b)),pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(s),git_blob:H.gitBlobOfText(s,H.utf8)});
 const tuple=r=>({module:r.module,imports:r.imports,source_sha256:r.source_sha256,object_sha256:r.object_sha256});
 const inverse=JSON.parse(C["complete_execution_inverse.json"]),manifest=JSON.parse(C["controls_manifest.json"]),old={};
 for(const r of manifest.files){old[r.path]=C[r.path];ok("current execution "+r.path,H.utf8(C[r.path]).length===r.bytes&&H.sha256(C[r.path])===r.sha256);}
 old["controls_manifest.json"]=C["controls_manifest.json"];
 for(const r of inverse.changed_files){ok("inverse current "+r.current_path,eq(pin(old[r.current_path]),r.current));delete old[r.current_path];old[r.baseline_path]=r.complete_baseline_text;}
 for(const r of inverse.removed_files)old[r.path]=r.complete_original_text;
 for(const r of inverse.added_files)delete old[r.path];
 ok("exact original621 manifest",H.sha256(old["controls_manifest.json"])==="9b25c2cb82e1605451b1604d90a25534524f2ebfcb5aa1d7f39f1d4e6fa15b6d");
 const oldManifest=JSON.parse(old["controls_manifest.json"]);
 for(const r of oldManifest.files)ok("whole original inverse "+r.path,H.utf8(old[r.path]).length===r.bytes&&H.sha256(old[r.path])===r.sha256);
 ok("complete50-to47 inverse",Object.keys(old).length===50&&manifest.files.length===46&&inverse.unchanged_files.length===36&&inverse.changed_files.length===11&&inverse.removed_files.length===3&&inverse.added_files.length===0);
 const plan=JSON.parse(C["target_plan.json"]),oldPlan=JSON.parse(old["target_plan.json"]),core=JSON.parse(C["core623.json"]),oldCore=JSON.parse(old["core620.json"]),spec=JSON.parse(P["copy621_spec.json"]),selected=JSON.parse(P["selected288_pairs.json"]),prior=JSON.parse(P["prior_selected285_pairs.json"]),accept=JSON.parse(P["original621_acceptance.json"]),artifact=JSON.parse(P["retained_artifact_metadata.json"]).artifacts,closure=JSON.parse(C["accepted288_closure.json"]),catalog=JSON.parse(C["provider_catalog.json"]),pinput=JSON.parse(C["provider_inputs/original621.json"]),delta=JSON.parse(C["control_delta.json"]),pdelta=JSON.parse(P["source_delta.json"]);
 ok("exact current623 identity",H.sha256(C["core623.json"])==="b12c0801401178fa3430f0ce68a412aa37253e2f06060d3e6fd0cd130fa7b9e6"&&H.gitBlobOfText(C["core623.json"],H.utf8)==="02713f656b3e523bac200b5c2f1fd284e9546b17");
 ok("literal old620 prefix",core.accepted_count===623&&core.pairs.length===623&&eq(core.pairs.slice(0,620),oldCore.pairs));
 ok("actual prefix acceptance",accept.status==="ACCEPTED_EXACT_THREE_ORIGINAL_PREFIX_BATCH_FAILED"&&accept.whole_batch_passed===false&&accept.whole_batch_acceptance===null&&eq(accept.new_pairs,core.pairs.slice(620))&&eq(accept.accepted_ordinals,[621,622,623]));
 ok("original621 run and sole exact artifact",accept.run===51984742811&&accept.job===160729110362&&accept.attempt===1&&artifact.length===1&&artifact[0].id===17926018862&&artifact[0].size_in_bytes===2941267084&&artifact[0].digest==="sha256:5048a7b7b03934f999e1af95cdf31bbcaf943f84debc14abada73bdf28e603a8");
 ok("artifact original head binding",artifact[0].workflow_run.id===accept.run&&artifact[0].workflow_run.head_sha===accept.original_candidate&&accept.original_candidate==="e6f5ed05b0e50c219984975546a579cf6101062e");
 for(const[path,p]of Object.entries(spec.input_pins))ok("spec input "+path,eq(pin(P[path]),p));
 for(const r of pinput.files)ok("consumer provider input "+r.path,eq(pin(P[r.path]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
 ok("15 exact provider inputs",pinput.files.length===15&&plan.providers[0].input_manifest_sha256===H.sha256(C["provider_inputs/original621.json"]));
 const auth=new Map(core.pairs.map((r,i)=>[r.module,{ordinal:i+1,...r}])),priorMap=new Map(prior.map(r=>[r.module,r])),fresh=new Map(accept.successful_targets.map(r=>[r.module,r])),seen=new Set(),suffixes=new Set();let previous=0,total=0,newCount=0;
 ok("selected cardinality",selected.length===288&&prior.length===285&&fresh.size===3);
 for(const row of selected){
  const a=auth.get(row.module),label=row.module;
  ok("accepted ordered tuple "+label,!!a&&row.ordinal===a.ordinal&&row.ordinal>previous&&!seen.has(label)&&eq(tuple(row),tuple(a)));
  ok("accepted closed imports "+label,row.imports.every(d=>!d.startsWith("P196.")||seen.has(d)));
  seen.add(label);previous=row.ordinal;
  const isNew=fresh.has(label),origin=isNew?fresh.get(label):priorMap.get(label);
  ok("qualified same main root "+label,!!origin&&row.original_location==="p196_native621_k7_same_c/lean"&&row.provenance===(isNew?"ORIGINAL621_ACCEPTED_PREFIX_TARGET":"ORIGINAL621_SELECTED285_INPUT"));
  if(isNew){newCount++;const t=oldPlan.targets[origin.position-1],cmd=origin.original_builder_result.steps[0].command;
   ok("original accepted success "+label,row.ordinal===620+origin.position&&origin.source_sha256===row.source_sha256&&origin.object_sha256===row.object_sha256&&eq(t.direct_imports,row.imports)&&cmd.at(-3)==="-o"&&cmd.at(-2)===origin.object_path&&cmd.at(-1)==="/home/runner/work/_temp/p196_native621_k7_same_c/lean/"+label.replaceAll(".","/")+".lean");
  }else ok("prior285 identity "+label,origin.ordinal===row.ordinal&&eq(tuple(row),tuple(origin)));
  for(const[kind,ext]of [["source",".lean"],["object",".olean"]]){
   const p=row[kind],rel=label.replaceAll(".","/")+ext,suffix="p196_native621_k7_same_c/lean/"+rel,size=isNew?(kind==="source"?oldPlan.targets[origin.position-1].source_bytes:origin.object_bytes):origin[kind].bytes;
   ok("member pin "+label+" "+kind,p.relative===rel&&p.archive_suffix===suffix&&p.original_absolute_path==="/home/runner/work/_temp/"+suffix&&p.full_archive_member===null&&p.bytes===size&&p.bytes>0&&p.bytes<=67108864&&p.sha256===row[kind+"_sha256"]&&p.mode==="0444"&&!suffixes.has(suffix));
   suffixes.add(suffix);total+=p.bytes;
  }
 }
 ok("exact288 complete byte selection",seen.size===288&&newCount===3&&suffixes.size===576&&total===173040532&&total+560416578===733457110);
 ok("failed target not an accepted input",!seen.has(oldPlan.targets[3].module)&&!auth.has(oldPlan.targets[3].module)&&accept.failed_target.position===4);
 ok("exact retained runtime",spec.auxiliary_runtime_archive.archive_suffix==="p196_native621_original616_copy285/runtime/P196_Completion36_Runtime_51818078399.zip"&&spec.auxiliary_runtime_archive.relative===oldPlan.providers[0].runtime_archive.relative&&spec.auxiliary_runtime_archive.bytes===560416578&&spec.auxiliary_runtime_archive.sha256==="52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38");
 ok("explicit exact expanded-size guard",spec.guards.max_archive_expanded_bytes===2941267084&&spec.guards.max_archive_expanded_bytes===spec.artifact.size_in_bytes&&spec.guards.max_archive_members===10000&&spec.guards.max_accepted_source_or_object_member_bytes===67108864&&spec.guards.transport_disk_free_minimum_bytes===3741833058);
 ok("unobserved prefix and CRC retained",spec.member_identity.full_zip_prefix_observed===false&&spec.member_identity.crc32_observed===false&&spec.auxiliary_runtime_archive.full_archive_member===null);
 const provider=P["copy_original621_selected288.py"];
 ok("restored provider exact preloss source",H.sha256(provider)==="ca2114b447fa86166ad35207655dd1a7f6255221c1a960041ac6dbeb2fe2b170");
 ok("spec pin exact provider binding",H.sha256(P["copy621_spec.json"])==="48865196e74f81cfc9cce78ddb312cccd7b5a49eb7842c3af7a3d6b620c2460a"&&provider.includes('SPEC_SHA = "'+H.sha256(P["copy621_spec.json"])+'"'));
 let po=provider;for(const r of pdelta.changed_complete_sections){ok("provider full changed section "+r.current_section,po.includes(r.complete_current_text)&&H.sha256(r.complete_current_text)===r.current.sha256&&H.sha256(r.complete_baseline_text)===r.baseline.sha256);po=po.replace(r.complete_current_text,r.complete_baseline_text);}
 ok("whole provider inverse exact",po===P["history/copy_original616_selected285.py"]&&H.sha256(po)==="6cd96c18bd428773467991c3a07e3e4c7914d951d49640f8ba0dc2cb0250db2f"&&pdelta.unchanged_complete_sections.length===8);
 for(const needle of ["MAX_ARCHIVE_EXPANDED = ARTIFACT_BYTES","require(len(infos) <= 10000","len(matches) == 1","current_prefix == prefix","len(resolved) == 577",'destination.open("xb")',"destination.chmod(0o444)","Encrypted archive member","Archive directory/type mismatch","selected288_members.partial.json",'copy621_receipt.json'])ok("provider code guard "+needle,provider.includes(needle));
 ok("single copy-only mechanism",provider.split("module.download_artifact(").length-1===1&&provider.split("archive.open(").length-1===1&&!provider.includes("extractall(")&&!provider.includes("subprocess.")&&!provider.includes("builder.build("));
 ok("catalog exact same ordered288",eq(catalog.providers.original621,selected)&&catalog.union_pairs===288&&catalog.selected_pairs===288&&catalog.excluded_superset_modules.length===0&&H.sha256(C["provider_catalog.json"])===plan.provider_catalog.sha256);
 ok("closure binds exact current metadata",plan.authority.closure_sha256===H.sha256(C["accepted288_closure.json"])&&plan.authority.core_sha256===H.sha256(C["core623.json"])&&closure.count===288&&closure.accepted_count===623&&closure.pairs.every((r,i)=>eq(tuple(r),tuple(selected[i]))));
 const previousTargets=new Set(),needed=new Set();
 function visit(m){if(!m.startsWith("P196.")||needed.has(m))return;const r=auth.get(m);ok("accepted dependency available "+m,!!r);if(!r)return;needed.add(m);r.imports.forEach(visit);}
 ok("fixed30/117/394876",plan.targets.length===30&&plan.targets.reduce((n,t)=>n+t.expected_audits.length,0)===117&&plan.targets.reduce((n,t)=>n+t.source_bytes,0)===394876);
 for(let i=0;i<plan.targets.length;i++){const t=plan.targets[i],s=C[t.source_file],imports=[...s.matchAll(/^import[ \t]+([A-Za-z_][A-Za-z_0-9.']*)[ \t]*$/gm)].map(m=>m[1]),audits=[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1].trim());
  ok("target exact source "+t.module,H.sha256(s)===t.source_sha256&&H.utf8(s).length===t.source_bytes&&H.gitBlobOfText(s,H.utf8)===t.source_git_blob);
  ok("target imports/audit names "+t.module,eq(imports,t.direct_imports)&&audits.length===t.expected_audits.length&&audits.every((a,j)=>t.expected_audits[j]===a||t.expected_audits[j].endsWith("."+a)));
  ok("target never accepted/duplicated "+t.module,!auth.has(t.module)&&!previousTargets.has(t.module));
  if(i>0)ok("literal old5–33 "+t.module,JSON.stringify(t)===JSON.stringify(oldPlan.targets[i+3])&&s===old[t.source_file]);
  for(const dep of imports)if(!previousTargets.has(dep))visit(dep);previousTargets.add(t.module);
 }
 ok("exact transitive288 no extras",needed.size===288&&[...needed].every(m=>seen.has(m)));
 ok("accepted original first3 not replayed",oldPlan.targets.slice(0,3).every(t=>!previousTargets.has(t.module)));
 ok("repair8898/full119/Root adoption",plan.targets[0].source_sha256==="88986b83724100d6128ee9a15ab53632d518fd17bca591812b404b60c6b9720d"&&plan.targets[0].source_review.checks===119&&plan.targets[0].source_review.root_authentication.sha256==="697a2a8cd4ad0b5833637715ef1bb9441514aa01deb0f8dbbb245267160618c0");
 const selection=JSON.parse(C["source_selection.json"]);ok("literal ordered source selection",selection.ordered_targets.length===30&&selection.ordered_targets.every((r,i)=>r.module===plan.targets[i].module&&r.original_position===i+4&&r.source_sha256===plan.targets[i].source_sha256));
 for(const n of ["trusted_build.py","install_runtime36.py","historical_inventory_downloader.py","validate_static.py","action_pins.json","runtime_provider_metadata.json"])ok("unchanged executed component "+n,C[n]===old[n]);
 ok("all proof resources/acceptance mechanisms unchanged",eq(plan.resources,oldPlan.resources)&&eq(plan.acceptance,oldPlan.acceptance));
 const rt={...plan.runtime},oldrt={...oldPlan.runtime};delete rt.transport;delete oldrt.transport;ok("all runtime tools/paths/inventory exact",eq(rt,oldrt));
 function sections(s){const m=[...s.matchAll(/^def ([A-Za-z_][A-Za-z_0-9]*)\(/gm)],out={header:s.slice(0,m[0].index)};m.forEach((v,i)=>out[v[1]]=s.slice(v.index,m[i+1]?.index??s.length));return out;}
 const hs=sections(old["run_new_targets.py"]);
 for(const r of delta.harness_literal_substitutions){ok("harness literal "+r.section+" "+r.before,hs[r.section].split(r.before).length-1===r.occurrences);hs[r.section]=hs[r.section].split(r.before).join(r.after);}
 ok("whole harness exact forward",Object.values(hs).join("")===C["run_new_targets.py"]);
 for(const n of delta.unchanged_harness_sections)ok("unchanged verifier "+n,sections(old["run_new_targets.py"])[n]===sections(C["run_new_targets.py"])[n]);
 function edits(s,rows,label){for(const r of rows){ok(label+" literal "+r.before,s.split(r.before).length-1===r.occurrences);s=s.split(r.before).join(r.after);}return s;}
 ok("whole runtime exact forward",edits(old["restore_runtime36.py"],delta.runtime_literal_substitutions,"runtime")===C["restore_runtime36.py"]);
 ok("whole workflow exact forward",edits(C["history/original621_workflow.yml.txt"],delta.workflow_literal_substitutions,"workflow")===C["workflow.template.yml.txt"]);
 ok("only induced preloss harness pin",H.sha256(C["run_new_targets.py"].replace(H.sha256(C["target_plan.json"]),"a10603013d7f74dc2fdcfdd2795805dc2bf5b70a5fac32f6904fe48ad27b5121"))==="ccfdef71eda30a149f08877ad8da8af9abda225e96335cb06142bdedfcfd5b90");
 ok("only induced preloss runtime pin",H.sha256(C["restore_runtime36.py"].replace(H.sha256(C["target_plan.json"]),"a10603013d7f74dc2fdcfdd2795805dc2bf5b70a5fac32f6904fe48ad27b5121"))==="e358e6c3b56d448f39524d93331d6c25540a3feff008044ed1fafc845e6dec49");
 const wf=C["workflow.template.yml.txt"],hw=C["run_new_targets.py"];
 ok("embedded execution manifest",wf.includes("--manifest-sha "+H.sha256(C["controls_manifest.json"])));
 ok("embedded exact plan",hw.includes('PLAN_SHA = "'+H.sha256(C["target_plan.json"])+'"')&&C["restore_runtime36.py"].includes('PLAN_SHA = "'+H.sha256(C["target_plan.json"])+'"'));
 for(const n of ['"completed_targets": report["completed_targets"]','"active_target": report.get("active_target")','"original_result_sha256": sha(output)','"tools_before": report.get("tools_before")','"tools_after": report.get("tools_after")','"all288_provider_pairs_runtime_zip_and_receipts_unchanged"','"all288_and30_sources_tools_and_verified_prefix_unchanged"'])ok("full original passive projection "+n,hw.includes(n));
 ok("no runtime extra download",!C["restore_runtime36.py"].includes("download_artifact(")&&plan.runtime.transport.additional_downloads===0&&plan.runtime.transport.provider_id==="original621");
 ok("Root branch/attempt/repo guards",wf.includes("ci/ffba-three-same-j-repair624-20261223")&&wf.includes("github.run_attempt == 1")&&wf.includes("github.repository == 'taco-jpg/p196-algorithm'")&&wf.includes("cancel-in-progress: false"));
 ok("read-only action permissions/token isolation",wf.includes("contents: read")&&wf.includes("actions: read")&&wf.includes("persist-credentials: false")&&wf.split("P196_GITHUB_TOKEN:").length-1===1);
 ok("always-run retained evidence",wf.includes("if: always()")&&wf.includes("include-hidden-files: true")&&wf.includes("compression-level: 0")&&wf.includes("retention-days: 90")&&wf.includes("p196_native624_original621_copy288")&&wf.includes("p196_native624_three_same_j_remaining"));
 ok("job and step timeouts unchanged",eq([...wf.matchAll(/timeout-minutes: (\d+)/g)].map(x=>x[1]),[...C["history/original621_workflow.yml.txt"].matchAll(/timeout-minutes: (\d+)/g)].map(x=>x[1])));
 ok("inactive parent and59 inherited workflows",delta.candidate.parent==="33b3d2ceec37f1f8f5b35e52dcca9d33d2f56272"&&delta.candidate.inherited_workflows===59&&delta.candidate.ref_created===false);
 return {schema:"p196-native624-restored-packet-data-validation/v1",status:failures.length?"FAIL":"PASS_SOURCE_DATA_ONLY_NATIVE_PENDING",checks:checks.length,failures,all_checks:checks,scope:{targets:30,audits:117,accepted_inputs:288,current_authority:623,source_bytes:394876,pair_bytes:total,selected_total_bytes:total+560416578},execution:{python:0,ast:0,provider:0,payload:0,installer:0,compiler:0,checker:0,accepted_replay:0,original_log:0,ref:0,workflow:0}};
}
