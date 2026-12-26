function verifyThird50Independent(files,A,H) {
  const checks=[], ck=(id,passed)=>checks.push({id,passed:!!passed});
  const canon=x=>x===undefined?"<undefined>":x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
  const eq=(x,y)=>canon(x)===canon(y),J=p=>JSON.parse(files[p]),pin=p=>H.fingerprint(files[p]),own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
  const P=J("gate_pins.json"),B=J("original49/gate_pins.json"),R=J("CONTROL_REVIEW_REQUIREMENTS.json"),M=J("BODY_BINDINGS.json"),meta=J("AUTHOR_BASELINE_BINDINGS.json"),C=meta.config;
  const rows=M.rows.map(x=>({...x})); for(const path of M.excluded)rows.push({path,...pin(path)});
  rows.sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
  const by=Object.fromEntries(rows.map(x=>[x.path,x])), actual=Object.fromEntries(A.tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
  const safe=p=>typeof p==="string"&&p.length>0&&!p.startsWith("/")&&!p.includes("\\")&&!p.includes("\0")&&!p.split("/").some(x=>!x||x==="."||x===".."||x.toUpperCase()==="TRANSFER_PRIVATE.JSON");
  ck("current_raw_commit",A.raw.sha===A.cfg.commit&&A.raw.tree.sha===A.cfg.tree&&A.raw.parents.length===1&&A.raw.parents[0].sha===A.cfg.parent);
  ck("actual_parent_preserved",A.earlyRaw.sha===A.cfg.parent&&A.earlyRaw.parents.length===1&&A.earlyRaw.parents[0].sha===C.acceptance);
  ck("current_full_tree_untruncated",!A.tree.truncated&&A.tree.sha===A.cfg.packet&&Object.keys(actual).length===2229&&A.tree.tree.length===2717);
  ck("exact_current_count",rows.length===2229&&Object.keys(by).length===2229&&Object.keys(P.files).length===2228);
  ck("manifest_whole_equal",files["SOURCE_MANIFEST.json"]===files["BODY_BINDINGS.json"]&&eq(M.excluded,["SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json"]));
  for(const r of rows){
    const t=actual[r.path];
    ck("actual_current:"+r.path,!!t&&t.sha===r.git_blob_sha1&&t.mode===r.mode&&t.size===r.bytes&&r.mode==="100644"&&safe(r.path));
    ck("current_pin:"+r.path,r.path==="gate_pins.json"?!own(P.files,r.path):P.files[r.path]===r.sha256);
  }
  const calc=H.buildGitTree(rows,H), computedTrees=Object.fromEntries(calc.trees.map(t=>[t.path,t]));
  ck("current_tree_independent_reconstruction",calc.sha===A.cfg.packet);
  for(const t of A.tree.tree.filter(x=>x.type==="tree"))ck("actual_directory:"+t.path,computedTrees[t.path]?.sha===t.sha&&t.mode==="040000");
  for(const p of Object.keys(files)){
    const r=by[p],h=pin(p);ck("complete_body:"+p,!!r&&h.bytes===r.bytes&&h.sha256===r.sha256&&h.git_blob_sha1===r.git_blob_sha1);
  }
  ck("complete_text_coverage",Object.keys(files).length===182&&A.reads.length===182&&new Set(A.reads.map(x=>x.path)).size===182);
  for(const read of A.reads)ck("read_binding:"+read.path,!!by[read.path]&&["bytes","sha256","git_blob_sha1","mode"].every(k=>read[k]===by[read.path][k]));
  ck("all_new_texts_whole",rows.filter(r=>!r.path.startsWith("original49/")&&!r.path.endsWith(".olean")).every(r=>own(files,r.path)));

  const baseActual=Object.fromEntries(A.baselineTree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
  const preserve=J("BASELINE49_PRESERVATION.json"),preserveMap=Object.fromEntries(preserve.files.map(x=>[x.original_path,x]));
  ck("real_baseline_parent_review",A.baselineRaw.sha===C.baseline&&A.baselineRaw.tree.sha===C.baseline_tree&&A.baselineRaw.parents.length===1&&A.baselineRaw.parents[0].sha==="a0038d8ebc98c28df799ff3dc0d99317bf7ff1cd");
  ck("real_baseline_tree",!A.baselineTree.truncated&&A.baselineTree.sha===C.baseline_packet&&Object.keys(baseActual).length===2062&&meta.baseRows.length===2062);
  const br=J("original49/INDEPENDENT_CONTROL_REVIEW.json"),brpin=pin("original49/INDEPENDENT_CONTROL_REVIEW.json");
  ck("genuine_previous_review_attachment",A.baselineReviewRaw.sha==="a0038d8ebc98c28df799ff3dc0d99317bf7ff1cd"&&A.baselineReviewRaw.parents.length===1&&A.baselineReviewRaw.parents[0].sha==="67c90f7541ced8015e1b7f919cd4e6daee675be9"&&A.baselineReviewNormal.files.some(x=>x.filename==="research/checkpoints/f86-fourteen-plateau-repaired-independent-control-review-20261225/INDEPENDENT_CONTROL_REVIEW.json"&&x.sha===brpin.git_blob_sha1&&x.status==="added"));
  ck("genuine_previous_status",br.schema===1&&br.status==="PASS_FOURTEEN_REPAIRED49_SOURCE_CONTROL_REVIEW_INACTIVE"&&brpin.sha256==="19d528ba66d855dbaa9bae476bbecaf5eebbbbf3f5b5a9fdb6146ce420fcef39");
  const priorImmutable=Object.fromEntries(Object.entries(B.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"));
  ck("genuine_previous_complete_map",eq(br.approved_immutable_input_sha256,priorImmutable)&&Object.keys(priorImmutable).length===2060&&eq(br.approved_scope,B.new_scope)&&eq(br.approved_limits,P.limits)&&br.approved_workflow_sha256===B.files["WORKFLOW.yml"]&&br.approved_input_handoff_sha256===B.files["ACCEPTED49_HANDOFF.json"]);
  ck("previous_enabled_and_current_disabled",B.enabled===true&&P.enabled===false&&B.new_scope.accepted_inputs===49);
  for(const r of meta.baseRows){
    const t=baseActual[r.path],cur=by["original49/"+r.path],ps=preserveMap[r.path];
    ck("baseline_actual:"+r.path,!!t&&t.sha===r.git_blob_sha1&&t.size===r.bytes&&t.mode===r.mode);
    ck("baseline_retained:"+r.path,!!cur&&["bytes","sha256","git_blob_sha1","mode"].every(k=>cur[k]===r[k])&&!!ps&&ps.current_path==="original49/"+r.path&&["bytes","sha256","git_blob_sha1","mode"].every(k=>ps[k]===r[k]));
    ck("baseline_original_pin:"+r.path,r.path==="gate_pins.json"?r.sha256===pin("original49/gate_pins.json").sha256:B.files[r.path]===r.sha256);
  }
  ck("baseline_subtree_identity",H.buildGitTree(meta.baseRows,H).sha===C.baseline_packet&&computedTrees.original49.sha===C.baseline_packet);

  for(const [path,prefix,tree,count] of [["SOURCE_CURRENT_BINDINGS.json","source_current",A.sourceTree,102],["ORIGINAL_SELECTED_CUSTODY_BINDINGS.json","selected_custody",A.custodyTree,17]]){
    const g=J(path),ta=Object.fromEntries(tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
    ck("graft_actual_tree:"+prefix,!tree.truncated&&tree.sha===g.packet_tree&&Object.keys(ta).length===count&&g.files.length===count&&computedTrees[prefix].sha===tree.sha);
    for(const r of g.files){const q=by[prefix+"/"+r.path],t=ta[r.path];ck("graft_actual:"+prefix+"/"+r.path,!!t&&!!q&&r.current_path===prefix+"/"+r.path&&["bytes","sha256","git_blob_sha1","mode"].every(k=>q[k]===r[k])&&t.sha===r.git_blob_sha1&&t.mode===r.mode&&t.size===r.bytes);}
  }
  ck("all102_source_review_whole",J("SOURCE_CURRENT_BINDINGS.json").files.every(r=>own(files,r.current_path)));
  ck("baseline_whole_binary_qualification",J("ORIGINAL_SELECTED_CUSTODY_BINDINGS.json").selected_only===true&&J("ORIGINAL_SELECTED_CUSTODY_BINDINGS.json").full_archive===false&&meta.coverage.object_binary_fresh_read_by_this_author===false);

  for(const [key,oldPath,newPath,n] of [["CONTROLLER_DELTA.json","original49/run_gate.py","run_gate.py",7],["WORKFLOW_DELTA.json","original49/WORKFLOW.yml","WORKFLOW.yml",9]]){
    const d=J(key);let s=files[oldPath];
    ck("delta_boundaries:"+key,d.groups.length===n&&d.whole_forward_inverse===true&&d.before.sha256===pin(oldPath).sha256&&d.after.sha256===pin(newPath).sha256);
    for(let i=0;i<d.groups.length;i++){const g=d.groups[i];ck("delta_forward_count:"+key+":"+i,s.split(g.before).length-1===g.occurrences);s=s.split(g.before).join(g.after);}
    ck("delta_whole_forward:"+key,s===files[newPath]);s=files[newPath];
    for(let i=d.groups.length-1;i>=0;i--){const g=d.groups[i];ck("delta_inverse_count:"+key+":"+i,s.split(g.after).length-1===g.occurrences);s=s.split(g.after).join(g.before);}
    ck("delta_whole_inverse:"+key,s===files[oldPath]);
  }
  const plain=p=>Object.fromEntries(Object.entries(p).filter(([k])=>k!=="files")),before=plain(B),after=plain(P),cd=J("CONFIG_DELTA.json");
  const changed=[...new Set([...Object.keys(before),...Object.keys(after)])].filter(k=>!eq(before[k],after[k])).sort();
  ck("config15_exact_change_set",cd.groups.length===15&&eq(cd.groups.map(x=>x.key).sort(),changed));
  const restored=JSON.parse(JSON.stringify(after));
  for(const g of cd.groups){ck("config_exact:"+g.key,own(before,g.key)===g.had_before&&own(after,g.key)===g.had_after&&eq(g.before,own(before,g.key)?before[g.key]:null)&&eq(g.after,own(after,g.key)?after[g.key]:null));if(g.had_before)restored[g.key]=g.before;else delete restored[g.key];}
  ck("config_complete_inverse",eq(restored,before));
  const c=files["run_gate.py"],w=files["WORKFLOW.yml"],old=files["original49/run_gate.py"];
  const native=s=>s.slice(s.indexOf("        def stage("),s.indexOf('        need(len(record["targets"])'));
  const nb=H.fingerprint(native(c));
  ck("native3921_identity",native(c)===native(old)&&nb.bytes===3921&&nb.sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
  const main=s=>s.slice(s.indexOf("\ndef main():"));
  const m0=main(old).replace('accepted_twelve_count=1,\n','accepted_twelve_count=1,\n');
  ck("main_changes_only_two_groups",J("CONTROLLER_DELTA.json").groups.filter(g=>main(c).includes(g.after)).length===2);
  for(const p of ["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","runtime_manifest.json"])ck("unchanged_full_helper:"+p,files[p]===files["original49/"+p]&&P.files[p]===B.files[p]);
  const expectedLimits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864},scope={accepted_inputs:50,new_modules:1,new_endpoints:1,native_stages:3};
  ck("exact_scope_resources",eq(P.new_scope,scope)&&eq(P.limits,expectedLimits)&&eq(P.runtime,B.runtime)&&eq(R.scope,scope)&&eq(R.limits,expectedLimits));
  const h=files["runtime_helpers.py"],rp=files["restore_imports.py"];
  ck("resource_helper_exact_calls",h.includes("os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})")&&h.includes("resource.setrlimit(resource.RLIMIT_AS, (MEMORY_BYTES,) * 2)")&&h.includes("resource.setrlimit(resource.RLIMIT_CPU, (WALL_SECONDS,) * 2)")&&h.includes("resource.setrlimit(resource.RLIMIT_STACK, (STACK_BYTES,) * 2)"));
  ck("stage_limits_stop_on_failure",c.includes("proc.wait(timeout=WALL_SECONDS)")&&c.includes("os.killpg(proc.pid, signal.SIGKILL)")&&c.includes('raise RuntimeError("Actual stage failure: " + label)')&&c.includes('"-DwarningAsError=true"')&&c.includes('"-DautoImplicit=false"'));
  ck("same_object_three_stages",c.includes('same_hash = objects[relative_object]')&&c.includes('stage(target, "official_replay", [str(checker), name])')&&c.includes('stage(target, "imported_audit", [str(compiler), *flags, "Audits/"')&&c.includes('need(digest(obj) == same_hash, "Same-object imported audit identity changed")'));
  ck("postcheck_failure_propagation",c.includes('result["status"] = "failed"')&&c.includes('need(result["status"] == "passed", "Frozen source/object/link/mode/runtime identity changed")')&&c.includes('row["postcheck"] = postcheck(new_object if row["returncode"] != 0 else None)'));
  ck("whole_root_link_guard",h.includes('elif name not in dirs or not path.is_dir() or path.is_symlink():')&&h.includes('failures.append("unexpected-entry:" + name)')&&h.includes('if link_count != len(plan):'));
  ck("runtime_guard_exact_complete",h.includes('and actual_parents == parents and len(paths) == 5151)')&&h.includes('allowed = set(expected) | set(parents)')&&h.includes('row.update(source_target=wanted["source_target"], target=os.readlink(path))'));
  const rt=J("runtime_manifest.json").files;
  ck("runtime_record_counts_modes",rt.length===5145&&rt.filter(x=>x.type==="file").length===4672&&rt.filter(x=>x.type==="directory").length===461&&rt.filter(x=>x.type==="symlink").length===12&&rt.filter(x=>!own(x,"mode")).length===12&&rt.filter(x=>!own(x,"mode")).every(x=>x.type==="symlink"));
  ck("current_5151_root_and_absent_historical_modes",P.runtime.actual_runtime_entry_count===5151&&P.runtime.hydrator_parent_count===6&&P.runtime.inventory_entry_count===5145&&P.runtime.inventory.sha256===pin("runtime_manifest.json").sha256);
  ck("full_restoration_without_proof",c.includes('len(intake["modules"]) == 50')&&c.includes('intake["native_commands_run"] == 0')&&c.includes('stat.S_IMODE(source.stat().st_mode) == stat.S_IMODE(obj.stat().st_mode) == 0o444')&&c.includes('set(snapshot) == set(plan)'));
  ck("current_root_disjointness",c.includes('a == b or a in b.parents or b in a.parents')&&c.includes('work.mkdir(parents=True, exist_ok=False)')&&c.includes('need(not obj.exists() and not obj.is_symlink()'));
  ck("no_old_proof_scope",c.includes('"old_source_compilations": 0')&&c.includes('"old_replays": 0')&&c.includes('"canonical_activation": False')&&c.includes('version_probes=0'));

  const r=J("source_current/INDEPENDENT_SOURCE_REVIEW.json"),e=J("ENDPOINTS.json").endpoints[0],t=P.targets[0],module=t.module,ep=t.endpoints[0],short=ep.split(".").pop();
  const s=files[t.source_file],aud=files[t.audit_file],st=s.split("theorem "+short)[1].split(" := by")[0],at=aud.split("\nexample")[1].split(" :=")[0];
  ck("genuine_b568_source_scope",r.schema===1&&r.status==="PASS_UNCOMPILED"&&r.candidate.commit===C.source_candidate&&r.module===module&&r.endpoint===ep&&eq(r.exact_source_scope,{new_modules:1,endpoints:1})&&r.static_verification.check_count===1831&&r.static_verification.failed.length===0);
  ck("current_source_audit_original_bytes",pin(t.source_file).bytes===35489&&pin(t.source_file).sha256==="3aa17fe71594824f6153cceddd4d3332d482651fbb76f4be87e31f0e2fb24a31"&&pin(t.audit_file).bytes===6460&&pin(t.audit_file).sha256==="a4fd192a6ee4452c2b40b99e619bb849d35d912bbca6b56189b8b7d30e4150bf");
  ck("full_source_audit_types_leading_lf",st[0]==="\n"&&at[0]==="\n"&&st===r.complete_source_type&&at===r.complete_literal_audit_type&&st===e.literal_type&&at===e.audit_literal_type&&e.full_declaration==="theorem "+short+st);
  ck("full_telescope17_14_five",e.public_telescope===r.public_telescope&&st.startsWith(e.public_telescope)&&at.startsWith(e.public_telescope)&&(e.public_telescope.match(/\([A-Za-z][A-Za-z0-9_]* :/g)||[]).length===17&&(e.public_telescope.match(/\(h[A-Za-z0-9_]* :/g)||[]).length===14&&e.original_binders===17&&e.original_premises===14&&e.conclusion_implications===5&&e.retained_full_previous_conclusions===true&&e.additional_public_premises===0&&e.literal_support.length===12);
  ck("actual_source_schema_guard",c.includes('source_review["exact_source_scope"] == {"new_modules":1,"endpoints":1}')&&c.includes('source_review["complete_source_type"] == source_type')&&c.includes('source_review["complete_literal_audit_type"] == audit_type')&&c.includes('source_review["native_acceptance"] is None'));
  ck("source_body_no_edits",J("SOURCE_CURRENT_BINDINGS.json").historical_source_metadata_unchanged===true&&J("DEPENDENCY_ADMISSION_RESOLUTION.json").historical_source_freeze_labels_unchanged===true&&r.native_acceptance===null);

  const manifest=J("accepted_imports.json"),oldManifest=J("original49/accepted_imports.json"),component=J("FOURTEEN_ACCEPTED_COMPONENT.json"),admission=J("ROOT_NATIVE_ACCEPTANCE.json");
  ck("actual_accepted_Fourteen_root_receipt",pin("ROOT_NATIVE_ACCEPTANCE.json").sha256==="cbdcb2b4bb07699474a8ae60b9ae64e86058fd124f7ca8c40aa7d0ac6c13f2ed"&&admission.status==="ACCEPTED_REPAIRED_FOURTEEN_ORIGINAL_THREE_STAGE_NATIVE"&&admission.root_data_review.check_count===4231&&admission.root_data_review.failed.length===0&&component.root_acceptance_commit===C.acceptance&&eq(component.root_acceptance,admission));
  ck("exact49plusOne_current_input",manifest.imports.length===50&&eq(manifest.imports.slice(0,49),oldManifest.imports)&&eq(manifest.imports[49],component.row)&&eq(manifest.providers,oldManifest.providers));
  for(let i=0;i<49;i++){ck("old_source_provider:"+i,eq(manifest.imports[i].source,oldManifest.imports[i].source));ck("old_object_provider:"+i,eq(manifest.imports[i].object,oldManifest.imports[i].object));ck("old_acceptance_metadata:"+i,eq(manifest.imports[i].original_acceptance,oldManifest.imports[i].original_acceptance));}
  const four=component.row.module,basePrefix="selected_custody/selected_originals/r64-fourteen-plateau-repaired-native/",run=J(basePrefix+"evidence/run.json"),target=admission.targets[0];
  ck("exact_original_admission_ownership",admission.original_run.run===51988424699&&admission.original_run.job===160740787970&&admission.original_run.attempt===1&&admission.original_run.head===C.baseline&&admission.original_run.log_attempts===1&&admission.original_run.artifact_attempts===0&&admission.original_selected_custody.full_archive_custody===false&&admission.original_selected_custody.selected_members===9);
  ck("original_successful_three_only",run.status==="passed"&&run.native_processes_started===3&&run.native_launch_attempts===3&&run.targets.length===1&&run.stages.length===3&&run.source_commit===C.baseline&&run.pins_sha256===pin("original49/gate_pins.json").sha256);
  ck("original_unknown_fields_and_trace_key",run.original_compiler_binary_sha256===null&&run.original_full_std_inventory===null&&component.row.original_provider_replay_key===null&&component.row.original_trace_sha256===null&&run.targets[0].trace_sha256===null&&run.targets[0].canonical_replay_key===null&&admission.original_compiler_binary_sha256===null&&admission.original_full_std_inventory===null);
  ck("original_failure_retained",admission.historical_failure.run===51979350587&&admission.historical_failure.preserved===true&&admission.historical_failure.rerun===false&&eq(component.row.original_acceptance.historical_failure,admission.historical_failure));
  const saved=J("selected_custody/ORIGINAL_SELECTED_BINDINGS.json"),axioms=["propext","Classical.choice","Quot.sound"];
  for(const role of ["source","audit","object"]){
    const rel=role==="audit"?"lean/Audits/"+four.split(".").pop()+".lean":(role==="source"?"lean/":"objects/")+four.replaceAll(".","/")+(role==="source"?".lean":".olean");
    const spec=saved["r64-fourteen-plateau-repaired-native/"+rel],p=basePrefix+rel,provider=role==="audit"?component.row.original_acceptance.audit:component.row[role];
    ck("provider_original_saved_"+role,eq(provider,{kind:"repository_file",repository:"taco-jpg/p196-algorithm",commit:C.custody,path:C.custody_root+"/selected_originals/r64-fourteen-plateau-repaired-native/"+rel,bytes:spec.bytes,sha256:spec.sha256,git_blob:spec.git_blob_sha1,original_mode:420})&&by[p].sha256===spec.sha256&&by[p].git_blob_sha1===spec.git_blob_sha1&&by[p].bytes===spec.bytes&&by[p].mode==="100644"&&spec.original_zip_mode===420);
  }
  ck("accepted_raw_object_exact",target.object.bytes===3722000&&target.object.sha256==="e0eb9c623f206b73dba5e08eb73a975fccd169daa9ac165a1e889a67f9640f83"&&target.object.git_blob_sha1==="feeec66188b9b8ee3a2d213029c85e41d3bc91ce");
  for(let i=0;i<3;i++){
    const stage=run.stages[i],pc=stage.postcheck,cmd=admission.exact_native_commands[i],log=files[basePrefix+"evidence/"+stage.log];
    ck("original_stage_command:"+i,stage.module===four&&stage.stage===["compile","official_replay","imported_audit"][i]&&stage.returncode===0&&stage.status==="passed"&&eq(Object.fromEntries(Object.keys(cmd).map(k=>[k,stage[k]])),cmd));
    ck("original_whole_log:"+i,H.fingerprint(log).sha256===stage.log_sha256&&(i===1?log==="":(()=>{const m=log.match(/^'([^']+)' depends on axioms:\s*\[([\s\S]*?)\]\s*$/);return !!m&&m[1]===target.endpoints[0]&&eq(m[2].split(",").map(x=>x.trim()),axioms);})()));
    ck("original49_and_same_new_object_guard:"+i,pc.status==="passed"&&pc.accepted_import_count===49&&pc.actual_link_count===49&&eq(pc.failures,[])&&eq(pc.mode_failures,[])&&eq(pc.restored_objects,{status:"passed",count:49})&&eq(pc.new_object_hashes,{[four.replaceAll(".","/")+".olean"]:target.object.sha256}));
    ck("original_runtime5151_guard:"+i,pc.runtime.status==="passed"&&pc.runtime.actual_entries===5151&&pc.runtime.declared_records===5145&&pc.runtime.declared_regular_files===4672&&pc.runtime.manifest_sha256===P.runtime.inventory.sha256&&pc.runtime.actual_records_sha256===pc.runtime.expected_records_sha256&&pc.runtime.actual_records_sha256==="8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"&&eq(pc.runtime.missing,[])&&eq(pc.runtime.extra,[])&&eq(pc.runtime.changed,[]));
  }
  const graph=Object.fromEntries(manifest.imports.map(x=>[x.module,x.imports])),full={...graph,[module]:t.source_imports},closure=J("EXACT_SOURCE_CLOSURE.json"),freeze=J("source_current/EXACT_SOURCE_CLOSURE.json"),resolution=J("DEPENDENCY_ADMISSION_RESOLUTION.json");
  ck("exact_closed51_87_5",eq(closure.graph,full)&&eq(closure.accepted_graph,graph)&&eq(closure.target_graph,{[module]:[four]})&&Object.keys(full).length===51&&Object.values(full).flat().filter(x=>x.startsWith("P196.")).length===87&&Object.values(full).flat().filter(x=>x==="Std").length===5&&closure.accepted_inputs===50&&closure.pending_inputs===0&&closure.pending_admission_inputs===0);
  const reached=new Set(),active=new Set();let valid=true;function visit(n){if(n==="Std")return;if(!full[n]||active.has(n)){valid=false;return;}if(reached.has(n))return;active.add(n);full[n].forEach(visit);active.delete(n);reached.add(n);}visit(module);
  ck("closed_graph_reachable_acyclic",valid&&reached.size===51);
  ck("historical_pending_separate_current_admission",eq(freeze.graph,closure.graph)&&freeze.pending_authority.native_acceptance===null&&r.closure.pending_native_admission===null&&eq(resolution.historical_pending_authority,freeze.pending_authority)&&eq(resolution.historical_source_review_closure,r.closure)&&eq(resolution.current_accepted_row,component.row)&&resolution.native_acceptance_of_new_targets===null);

  const claim=J("ACTUAL_NATIVE_CLAIM.json").task;
  ck("genuine_claim_snapshot",eq(J("ACTUAL_NATIVE_CLAIM.json"),meta.claim)&&claim.taskId==="p196-r64-fourteen-third-column-native-50-1-1"&&claim.owner==="bowen"&&claim.agentNumber===64&&claim.fence===1&&claim.status==="active"&&claim.resultEventId===null&&claim.updatedAt===1798311005221&&claim.expiresAt===1798311905221&&P.native_task_fence===1);
  ck("strict_route_first_attempt",c.includes('claim["fence"] == 1')&&c.includes('pins["native_task_fence"] == 1')&&c.includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"')&&c.includes('os.environ.get("GITHUB_EVENT_NAME") == "push"')&&w.includes("branches: [research/f86-fourteen-third-column-native-20261225]"));
  const code=["run_gate.py","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","original49/run_gate.py"];
  ck("required_current_review_contract",R.required_status==="PASS_FOURTEEN_THIRD_COLUMN50_SOURCE_CONTROL_REVIEW_INACTIVE"&&eq(R.review_descriptor_keys,["file","sha256"])&&eq(R.code_files,code)&&eq(R.approved_code_sha256,Object.fromEntries(code.map(p=>[p,by[p].sha256])))&&R.current_file_count===2229&&R.pin_count===2228&&R.immutable_approval_count===2227);
  ck("operative_two_key_descriptor",eq(P.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:P.files["INDEPENDENT_CONTROL_REVIEW.json"]})&&Object.keys(P.control_review).length===2);
  ck("full_current_review_guards",c.includes('review.get("approved_immutable_input_sha256") == immutable')&&c.includes('review.get("approved_code_sha256") == {n:files[n] for n in CODE}')&&c.includes('review.get("approved_workflow_sha256") == files["WORKFLOW.yml"]')&&c.includes('review.get("approved_input_handoff_sha256") == files["ACCEPTED50_HANDOFF.json"]'));
  ck("disabled_pending_no_self_approval",P.enabled===false&&J("INDEPENDENT_CONTROL_REVIEW.json").status==="PENDING_GENUINE_CURRENT_INDEPENDENT_CONTROL_REVIEW"&&P.activation_blockers.length===2);
  ck("workflow_readonly_exact150",w.includes("permissions:\n  contents: read\n  actions: read")&&w.includes("persist-credentials: false")&&w.includes("timeout-minutes: 150")&&w.includes("cancel-in-progress: false"));
  ck("workflow_current_schema",w.includes("pins.get('schema')!='"+P.schema+"'")&&c.includes("SCHEMA = '"+P.schema+"'"));
  ck("runtime_and_controller_status_propagate",w.includes('sys.exit(0 if row[\'status\']==\'passed\' else 1)')&&w.includes('if [ "$P196_R71_BOOTSTRAP_STATUS" -ne 0 ]; then exit "$P196_R71_BOOTSTRAP_STATUS"; fi')&&w.includes('exit "$P196_GLOBAL39_CONTROLLER_STATUS"'));
  const policy=J("OUTPUT_AND_PRESERVATION_POLICY.json"),projection=w.split("          text_targets={")[1].split("\n          }")[0],paths=[...projection.matchAll(/^\s*"([^"]+)":/gm)].map(x=>x[1]);
  ck("exact9_projection_members",paths.length===9&&new Set(paths).size===9&&eq(paths.slice().sort(),policy.post_seal_projection_paths.slice().sort()));
  ck("projection_source_audit_pins",projection.includes('"bytes":35489,"sha256":"'+t.source_sha256+'"')&&projection.includes('"bytes":6460,"sha256":"'+t.audit_sha256+'"'));
  ck("sealed_archive_precedes_projection",w.indexOf("with zipfile.ZipFile(out,'w'")<w.indexOf("text_targets={")&&w.indexOf("with zipfile.ZipFile(out,'w'")<w.indexOf("try:\n              texts={}"));
  ck("all_projection_validated_before_frames",w.indexOf("if total>16*1024*1024:")<w.indexOf("index=[]")&&w.indexOf("index=[]")<w.indexOf("'kind':'file'")&&w.includes("'projected_partial_objects_are_not_accepted':True")&&w.includes("'native_acceptance_claimed':False"));
  ck("projection_bound_and_zip_fallback",policy.per_file_projection_bytes===16777216&&policy.total_projection_bytes===16777216&&w.includes("meta['bytes']<=16*1024*1024")&&w.includes("'kind':'projection_error'")&&w.includes("'original_inner_archive':{'bytes':out.stat().st_size,'sha256':digest}")&&w.includes("- uses: actions/upload-artifact@v4\n        if: always()"));
  ck("exact_artifact_label",policy.upload_artifact_label==="f86-fourteen-third-column-"+String.fromCharCode(36)+"{{ github.run_id }}-"+String.fromCharCode(36)+"{{ github.run_attempt }}"&&w.includes("name: "+policy.upload_artifact_label)&&w.includes("r64-fourteen-third-column-native-evidence.zip"));
  const omitted=rows.filter(r=>r.path.endsWith(".olean")).map(r=>r.path).sort(),model=J("PIN_EXPORT_DATA_MODEL.json");
  ck("three_historical_export_omissions_only",omitted.length===3&&eq(omitted,model.omitted_paths)&&eq(omitted,policy.old_objects_omitted_only_from_future_export.map(x=>x.packet_path).sort()));
  for(const p of omitted)ck("historical_omission_still_fully_pinned:"+p,own(P.files,p)&&P.files[p]===by[p].sha256&&policy.old_objects_omitted_only_from_future_export.some(x=>x.packet_path===p&&x.sha256===by[p].sha256&&x.git_blob_sha1===by[p].git_blob_sha1&&x.bytes===by[p].bytes&&x.pin_and_provider_validation_required===true));
  ck("translated_pin_export_count",model.all_pin_rows_checked===2228&&model.present_pin_rows===2225&&model.omitted_pin_rows===3&&model.corrected_loop_passed===true&&model.archive_execution===0&&model.native_execution===0);
  const fin=J("FINALIZATION_CONTRACT.json");
  ck("root_finalization_boundaries",eq(fin.scope,scope)&&eq(fin.limits,expectedLimits)&&eq(fin.operative_review_descriptor_exact_keys,["file","sha256"])&&fin.old_accepted_proof_processes===0&&fin.allowed_root_finalization.gate_pins.includes("Only enabled false to true")&&fin.allowed_root_finalization.active_workflow.includes("Root alone"));

  const sameEntry=(a,b)=>a.path===b.path&&a.mode===b.mode&&a.type===b.type&&a.sha===b.sha;
  for(const [level,beforeT,afterT,allowed] of [["root",A.oldRoot,A.newRoot,"research"],["research",A.oldResearch,A.newResearch,"checkpoints"]]){
    ck("outside_root_unchanged:"+level,!beforeT.truncated&&!afterT.truncated&&beforeT.tree.length===afterT.tree.length&&beforeT.tree.filter(x=>x.path!==allowed).every(x=>afterT.tree.some(y=>sameEntry(x,y)))&&afterT.tree.filter(x=>!beforeT.tree.some(y=>sameEntry(x,y))).every(x=>x.path===allowed));
  }
  const oldCheck=A.oldCheckpoints.tree,newCheck=A.newCheckpoints.tree,added=newCheck.filter(x=>!oldCheck.some(y=>y.path===x.path));
  ck("exact_one_packet_addition",!A.oldCheckpoints.truncated&&!A.newCheckpoints.truncated&&newCheck.length===oldCheck.length+1&&oldCheck.every(x=>newCheck.some(y=>sameEntry(x,y)))&&added.length===1&&added[0].path===A.cfg.root.split("/").pop()&&added[0].sha===A.cfg.packet);
  ck("normal300_cap_disclosed",A.normal.files.length===300);
  ck("author11158_exact_reproduction",A.authorReproduction.check_count===11158&&A.authorReproduction.whole_report_exact===true&&A.authorReproduction.failed.length===0);
  ck("unique_ids",new Set(checks.map(x=>x.id)).size===checks.length);
  const failed=checks.filter(x=>!x.passed);
  return {schema:1,status:failed.length?"FAIL":"PASS_INDEPENDENT_CONTROL_DATA",check_count:checks.length,failed,checks,scope,current_file_count:2229,pinned_file_count:2228,immutable_approval_count:2227,code_hash_count:5,whole_text_inputs:Object.keys(files).length,coverage:A.reads.reduce((o,x)=>(o[x.method]=(o[x.method]||0)+1,o),{}),baseline2062_preserved:true,source_review_bodies102:true,selected_custody17:true,inverse_groups:{controller:7,workflow:9,config_non_file:15},native_body:nb,actions:{controller:0,helper:0,Python_AST:0,Lean:0,model:0,original_endpoint:0,ref:0},qualification:"Independent DATA and full control-source reading only. No current native execution, fresh raw binary read, full original ZIP custody, live lease or unused-route claim is inferred."};
}
