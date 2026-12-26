"use strict";
/* Independent immutable DATA review; no project-code execution. */
function verifyFourthPruningFifthControl(files,evidence,H){
 const checks=[],memo={};
 const check=(id,pass,detail)=>{const r={id,pass:!!pass};if(!pass&&detail!==undefined)r.detail=detail;checks.push(r);};
 const eq=(a,b)=>H.canon(a)===H.canon(b),parse=p=>JSON.parse(files[p]);
 const pin=p=>memo[p]||(memo[p]=H.fingerprint(files[p]));
 const count=(s,t)=>s.split(t).length-1,subset=(a,e)=>Object.entries(e).every(([k,v])=>eq(a[k],v));
 const cfg=evidence.candidate,packet=evidence.actual_packet,raw=evidence.actual_raw_commit;
 const pins=parse("gate_pins.json"),req=parse("CONTROL_REVIEW_REQUIREMENTS.json");
 const rows=packet.tree.filter(x=>x.type==="blob").map(x=>({path:x.path,mode:x.mode,bytes:x.size,git_blob_sha1:x.sha}));
 const byPath=Object.fromEntries(rows.map(r=>[r.path,r]));
 const sourceMap=parse("SOURCE_MANIFEST.json"),bodyMap=parse("BODY_BINDINGS.json"),mapRows=bodyMap.rows;
 const scope={accepted_inputs:51,new_modules:3,new_endpoints:3,native_stages:9};
 const limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864};
 const zeroActions={controller:0,helper:0,Python_AST:0,Lean:0,native:0,model:0,original_provider:0,ref:0};
 check("candidate.exact_commit",cfg.commit==="7649e7468c3899cb787968d7bfd46286de097e38");
 check("candidate.raw_commit",raw.sha===cfg.commit&&raw.tree.sha===cfg.tree&&raw.parents.length===1&&raw.parents[0].sha===cfg.parent);
 check("candidate.root_packet",cfg.root==="research/checkpoints/f86-fourteen-fourth-pruning-fifth-native-20261225"&&packet.sha===cfg.packet&&!packet.truncated);
 check("packet.counts",rows.length===2364&&packet.tree.length===2877&&new Set(rows.map(r=>r.path)).size===2364);
 const reconstructed=H.buildGitTree(rows,H),actualTrees=new Map(packet.tree.filter(r=>r.type==="tree").map(r=>[r.path,r.sha]));actualTrees.set("",packet.sha);
 check("packet.reconstructed_root",reconstructed.sha===cfg.packet&&reconstructed.tree_count===514);
 for(const t of reconstructed.trees)check("packet.tree."+t.path,actualTrees.get(t.path)===t.sha);
 for(const r of rows){
  check("packet.safe_regular."+r.path,r.mode==="100644"&&Number.isSafeInteger(r.bytes)&&r.bytes>=0&&/^[0-9a-f]{40}$/.test(r.git_blob_sha1)&&!r.path.startsWith("/")&&!r.path.includes("\\")&&!r.path.split("/").some(x=>x===".."||x==="."||!x)&&!/[\\\x00-\x1f]/.test(r.path));
  if(r.path!=="gate_pins.json")check("pin.present."+r.path,typeof pins.files[r.path]==="string"&&/^[0-9a-f]{64}$/.test(pins.files[r.path]));
 }
 check("pins.exact_path_set",eq(Object.keys(pins.files).sort(),rows.filter(x=>x.path!=="gate_pins.json").map(x=>x.path).sort()));
 check("maps.exact_equal",files["SOURCE_MANIFEST.json"]===files["BODY_BINDINGS.json"]);
 check("maps.self_exclusions",eq(bodyMap.excluded,["SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json"])&&mapRows.length===2361);
 check("maps.exact_paths",eq(mapRows.map(r=>r.path).sort(),rows.filter(r=>!bodyMap.excluded.includes(r.path)).map(r=>r.path).sort()));
 for(const r of mapRows)check("maps.binding."+r.path,subset(r,byPath[r.path]||{})&&r.sha256===pins.files[r.path]);
 const coverage=[...evidence.fresh_whole_reads,...evidence.previous_whole_reuses],cov=new Map(coverage.map(r=>[r.path,r])),recipe=parse("AUTHOR_DATA_INPUT_RECIPE.json");
 check("whole.coverage_counts",evidence.fresh_whole_reads.length===85&&evidence.previous_whole_reuses.length===66&&Object.keys(files).length===151&&coverage.length===151&&cov.size===151);
 check("whole.recipe_paths",eq(Object.keys(files).sort(),recipe.current_files.slice().sort())&&recipe.current_files[0]==="gate_pins.json");
 for(const p of recipe.current_files){
  const got=pin(p),actual=byPath[p],claimed=cov.get(p);
  check("whole.current_git."+p,actual&&got.bytes===actual.bytes&&got.git_blob_sha1===actual.git_blob_sha1&&actual.mode==="100644");
  check("whole.coverage_pin."+p,claimed&&subset(got,{bytes:claimed.bytes,sha256:claimed.sha256,git_blob_sha1:claimed.git_blob_sha1,mode:"100644"}));
  if(p!=="gate_pins.json")check("whole.current_sha."+p,got.sha256===pins.files[p]);
 }
 for(const [level,omit] of [["root","research"],["research","checkpoints"],["checkpoints",cfg.root.split("/").at(-1)]]){
  const a=evidence.ancestors.current[level],b=evidence.ancestors.parent[level];
  const flat=z=>z.tree.filter(x=>x.path!==omit).map(x=>({path:x.path,mode:x.mode,type:x.type,sha:x.sha})).sort((x,y)=>x.path<y.path?-1:1);
  check("outside."+level,eq(flat(a),flat(b)));
  check("outside.current_hash."+level,H.hashEntries(a.tree,H)===a.sha);
  check("outside.parent_hash."+level,H.hashEntries(b.tree,H)===b.sha);
 }
 const base=parse("BASELINE_CONTRACT.json"),pres=parse("BASELINE50_PRESERVATION.json"),baseBindings=parse("AUTHOR_BASELINE_BINDINGS.json"),basePins=parse("original50/gate_pins.json"),baseReview=parse("original50/INDEPENDENT_CONTROL_REVIEW.json");
 check("baseline.authority",base.commit==="1e29247b64bb17ecbb956800844514164753bdc3"&&base.genuine_control_review==="78164cada82a735f77e049a846429a92a23a0236"&&base.files===2229);
 check("baseline.subtree",actualTrees.get("original50")===base.packet_tree&&base.packet_tree==="f120180957e0ddd5979ce4842c5198f30040f69a");
 check("baseline.rows",pres.files.length===2229&&baseBindings.baseRows.length===2229);
 check("baseline.reconstructed",H.buildGitTree(baseBindings.baseRows,H).sha===base.packet_tree);
 const preserved=new Map(pres.files.map(r=>[r.original_path,r]));
 for(const r of baseBindings.baseRows){
  const q=byPath["original50/"+r.path],pr=preserved.get(r.path);
  check("baseline.actual."+r.path,q&&q.bytes===r.bytes&&q.git_blob_sha1===r.git_blob_sha1&&q.mode===r.mode);
  check("baseline.preserved."+r.path,pr&&pr.current_path==="original50/"+r.path&&pr.sha256===r.sha256&&pins.files[pr.current_path]===r.sha256);
 }
 check("baseline.operative_pins",pin("original50/gate_pins.json").sha256===base.original_pins_sha256);
 check("baseline.genuine_status",baseReview.schema===1&&baseReview.status==="PASS_FOURTEEN_THIRD_COLUMN50_SOURCE_CONTROL_REVIEW_INACTIVE");
 check("baseline.genuine_scope",eq(baseReview.approved_scope,basePins.new_scope)&&eq(baseReview.approved_limits,limits));
 check("baseline.genuine_immutable",eq(baseReview.approved_immutable_input_sha256,Object.fromEntries(Object.entries(basePins.files).filter(([k])=>k!=="INDEPENDENT_CONTROL_REVIEW.json"))));
 check("baseline.genuine_descriptor",eq(basePins.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:pin("original50/INDEPENDENT_CONTROL_REVIEW.json").sha256}));
 check("baseline.genuine_workflow",baseReview.approved_workflow_sha256===pin("original50/WORKFLOW.yml").sha256&&baseReview.approved_input_handoff_sha256===pin("original50/ACCEPTED50_HANDOFF.json").sha256);
 for(const name of ["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","runtime_manifest.json"])check("baseline.helper_exact."+name,files[name]===files["original50/"+name]);
 for(const name of ["SOURCE_CURRENT_BINDINGS.json","ORIGINAL_SELECTED_CUSTODY_BINDINGS.json"]){
  const g=parse(name);for(const r of g.files){const p=r.current_path,q=byPath[p];check("graft."+p,q&&q.bytes===r.bytes&&q.git_blob_sha1===r.git_blob_sha1&&q.mode===r.mode&&pins.files[p]===r.sha256);}
 }
 const newManifest=parse("accepted_imports.json"),oldManifest=parse("original50/accepted_imports.json"),component=parse("THIRD_ACCEPTED_COMPONENT.json"),admission=parse("ROOT_NATIVE_ACCEPTANCE.json");
 check("inputs.exact_51",newManifest.imports.length===51&&oldManifest.imports.length===50);
 check("inputs.original50_unchanged",eq(newManifest.imports.slice(0,50),oldManifest.imports));
 check("inputs.original_providers",eq(newManifest.providers,oldManifest.providers));
 check("inputs.appended_original",eq(newManifest.imports[50],component.row));
 check("inputs.closure_descriptor",eq(pins.closure,{file:"accepted_imports.json",sha256:pin("accepted_imports.json").sha256,expected_import_count:51}));
 const handoff=parse("ACCEPTED51_HANDOFF.json");
 check("inputs.handoff",handoff.original50_manifest_sha256===pin("original50/accepted_imports.json").sha256&&handoff.accepted51_manifest_sha256===pin("accepted_imports.json").sha256&&handoff.old_proof_execution===0&&handoff.new_consumers_accepted===false);
 check("admission.root_identity",pin("ROOT_NATIVE_ACCEPTANCE.json").bytes===22137&&pin("ROOT_NATIVE_ACCEPTANCE.json").sha256==="0f88c45f5b780062bbf9b389d4494a45d088ead7b0811030ec3cd84e5e187380"&&pin("ROOT_NATIVE_ACCEPTANCE.json").git_blob_sha1==="0277c429f64c82a90c2c834dae8a72dc4f041401");
 check("admission.genuine_schema",admission.status==="GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION"&&admission.accepted_modules===1&&admission.accepted_endpoints===1&&admission.accepted_inputs_before===50&&admission.branch_closure_count_after===51);
 check("admission.complete_separate",eq(component.root_acceptance,admission)&&component.root_acceptance_commit==="d2bba2f512ddcb61104cb56683a7eb53519301fb");
 check("admission.selected_only",admission.original_selected_custody.commit==="12da51bfd3a2ae595c46524fd09081efaa304511"&&admission.original_selected_custody.full_archive_custody===false);
 const accepted=admission.targets[0],object=accepted.object,newrow=newManifest.imports[50];
 check("admission.object_identity",object.bytes===3217248&&object.sha256==="e7a2f6ee5dbea1cbe5eaf05d4c083528c747ccd60f1d6f723440c25afb8778ce"&&object.git_blob_sha1==="7bd33a17c2ec9757bdd9f00b24d4813ad14194c6"&&object.crc32==="c6b56cc2");
 check("admission.binary_current_git",byPath["selected_custody/"+object.file]?.git_blob_sha1===object.git_blob_sha1&&byPath["selected_custody/"+object.file]?.bytes===object.bytes);
 check("admission.provider_object",newrow.object.sha256===object.sha256&&newrow.object.bytes===object.bytes&&newrow.object.git_blob===object.git_blob_sha1&&newrow.object.commit===admission.original_selected_custody.commit);
 check("admission.historical_modes",object.original_zip_mode===420&&object.mode==="100644"&&newrow.original_object_mode===420&&newrow.original_source_mode===420);
 for(const key of ["original_trace_sha256","trace_provider","original_provider_replay_key","original_canonical_replay_key","original_compiler_binary_sha256","original_full_std_inventory"])check("admission.null."+key,newrow[key]===null);
 check("admission.trace_key",accepted.trace_sha256===null&&accepted.canonical_replay_key===null);
 const runPath="selected_custody/selected_originals/r64-fourteen-third-column-native/evidence/run.json",run=parse(runPath),evRoot=runPath.slice(0,-"run.json".length);
 check("admission.run_identity",run.source_commit==="1e29247b64bb17ecbb956800844514164753bdc3"&&run.status==="passed"&&run.targets.length===1&&run.stages.length===3&&run.native_processes_started===3);
 check("admission.no_old_native",run.old_source_compilations===0&&run.old_replays===0&&run.version_probes===0&&run.canonical_key_updates===0&&run.canonical_activation===false);
 check("admission.native_commands",eq(run.stages.map(({module,stage,command,cwd,seconds,returncode,log_sha256})=>({module,stage,command,cwd,seconds,returncode,log_sha256})),admission.exact_native_commands));
 const objectRelative=accepted.module.replace(/\./g,"/")+".olean";
 for(const [i,s] of run.stages.entries()){
  check("admission.stage."+i,s.returncode===0&&s.status==="passed"&&s.module===accepted.module&&s.stage===["compile","official_replay","imported_audit"][i]);
  check("admission.log."+i,pin(evRoot+s.log).sha256===s.log_sha256);
  check("admission.postguard."+i,s.postcheck.status==="passed"&&s.postcheck.accepted_import_count===50&&s.postcheck.actual_link_count===50&&s.postcheck.restored_objects.status==="passed"&&s.postcheck.restored_objects.count===50&&s.postcheck.failures.length===0&&s.postcheck.mode_failures.length===0);
  check("admission.same_object."+i,eq(s.postcheck.new_object_hashes,{[objectRelative]:object.sha256}));
  const rt=s.postcheck.runtime;check("admission.runtime."+i,rt.status==="passed"&&rt.declared_records===5145&&rt.actual_entries===5151&&rt.declared_regular_files===4672&&rt.missing.length===0&&rt.extra.length===0&&rt.changed.length===0&&rt.actual_records_sha256===rt.expected_records_sha256);
 }
 for(const [label,desc] of [["source",accepted.source],["audit",accepted.audit]]){
  const p="selected_custody/selected_originals/"+desc.path.split("/selected_originals/")[1];
  check("admission."+label+"_whole",typeof files[p]==="string"&&pin(p).sha256===desc.sha256&&pin(p).bytes===desc.bytes&&pin(p).git_blob_sha1===desc.git_blob_sha1);
 }
 check("admission.original_source_alias",files["source_current/accepted/Third/Source.lean.txt"]===files["source_current/pending/Third/Source.lean.txt"]);

 const sourceTargets=pins.targets,endpoints=parse("ENDPOINTS.json").endpoints;
 check("source.three_targets",sourceTargets.length===3&&endpoints.length===3);
 check("source.review_authorities",eq(pins.current_source_commits,sourceTargets.map(t=>pins.source_authorities[t.module].candidate_commit)));
 const typeRows=[];
 for(const [i,t] of sourceTargets.entries()){
  const authority=pins.source_authorities[t.module],r=parse(authority.file),b=parse(authority.bindings_file),s=files[t.source_file],a=files[t.audit_file],ep=endpoints[i],short=t.endpoints[0].split(".").at(-1);
  check("source.review_pin."+i,pin(authority.file).sha256===authority.sha256&&pin(authority.file).bytes===authority.bytes&&pin(authority.file).git_blob_sha1===authority.git_blob_sha1);
  check("source.bindings_pin."+i,pin(authority.bindings_file).sha256===authority.bindings_sha256&&pin(authority.bindings_file).git_blob_sha1===authority.bindings_git_blob_sha1);
  check("source.genuine_schema."+i,r.schema===1&&r.status==="PASS_UNCOMPILED"&&r.candidate.commit===authority.candidate_commit&&r.module===t.module&&r.endpoint===t.endpoints[0]&&eq(r.exact_source_scope,{new_modules:1,endpoints:1})&&r.native_acceptance===null);
  check("source.bytes."+i,pin(t.source_file).bytes===t.source_bytes&&pin(t.source_file).sha256===t.source_sha256&&r.source.bytes===t.source_bytes&&r.source.sha256===t.source_sha256&&r.source.git_blob_sha1===pin(t.source_file).git_blob_sha1);
  check("source.audit."+i,pin(t.audit_file).bytes===t.audit_bytes&&pin(t.audit_file).sha256===t.audit_sha256&&r.audit.bytes===t.audit_bytes&&r.audit.sha256===t.audit_sha256&&r.audit.git_blob_sha1===pin(t.audit_file).git_blob_sha1);
  const marker="theorem "+short,at=s.indexOf(marker),type=s.slice(at+marker.length,s.indexOf(" := by",at)),ea=a.indexOf("example"),literal=a.slice(ea+"example".length,a.indexOf(" :=",ea));
  check("source.full_public_type."+i,at>=0&&count(s,marker)===1&&type===r.complete_source_type&&type===ep.literal_type&&type.startsWith("\n"));
  check("source.full_literal_type."+i,ea>=0&&count(a,"example")===1&&literal===r.complete_literal_audit_type&&literal===ep.audit_literal_type&&literal.startsWith("\n"));
  check("source.original_telescope."+i,type.startsWith(r.public_telescope)&&literal.startsWith(r.public_telescope)&&r.public_telescope===ep.public_telescope&&r.original_binders===17&&r.original_premises===14&&r.conclusion_implications===5);
  const names=[...r.public_telescope.matchAll(/\(([A-Za-z_][A-Za-z0-9_']*)\s*:/g)].map(m=>m[1]);
  check("source.actual_17_14."+i,names.length===17&&names.filter(n=>n.startsWith("h")).length===14);
  const prefix="\n    columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →";
  check("source.five_conclusion_implications."+i,type.slice(r.public_telescope.length).startsWith(prefix));
  check("source.one_import."+i,eq([...s.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]),t.source_imports)&&eq([...a.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]),t.audit_imports));
  check("source.no_untrusted_proof."+i,!/^\s*(?:axiom|constant)\b/m.test(s)&&!/\b(?:sorry|admit|native_decide)\b/.test(s)&&s.includes("set_option autoImplicit false"));
  check("source.complete_audit_application."+i,a.includes(" :=\n  "+t.endpoints[0]+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n\n#print axioms "+t.endpoints[0]+"\n"));
  check("source.literal_twelve_support."+i,ep.literal_support.length===12&&ep.native_acceptance===null&&ep.additional_public_premises===0);
  typeRows.push({module:t.module,endpoint:t.endpoints[0],candidate_commit:authority.candidate_commit,review_commit:authority.review_commit,source_file:t.source_file,audit_file:t.audit_file,source:pin(t.source_file),audit:pin(t.audit_file),review:pin(authority.file),bindings:pin(authority.bindings_file),complete_source_type:type,complete_literal_audit_type:literal,public_telescope:r.public_telescope,original_binders:17,original_premises:14,conclusion_implications:5,native_acceptance:null});
 }
 const closure=parse("EXACT_SOURCE_CLOSURE.json"),g=closure.graph,mods=Object.keys(g),oldMods=newManifest.imports.map(r=>r.module),newMods=sourceTargets.map(t=>t.module);
 check("closure.counts",closure.accepted_inputs===51&&closure.new_modules===3&&closure.endpoints===3&&closure.native_stages===9&&closure.total_nodes===54&&closure.project_edges===90&&closure.standard_edges===5&&closure.pending_inputs===0&&closure.pending_admission_inputs===0);
 check("closure.node_partition",eq(mods.slice().sort(),oldMods.concat(newMods).sort())&&new Set(mods).size===54);
 check("closure.accepted_graph",eq(closure.accepted_graph,Object.fromEntries(newManifest.imports.map(r=>[r.module,r.imports]))));
 check("closure.new_graph",eq(closure.target_graph,Object.fromEntries(sourceTargets.map(t=>[t.module,t.source_imports])))&&eq(closure.target_graph,handoff.target_graph));
 let pe=0,se=0;for(const [m,ds] of Object.entries(g))for(const d of ds){if(d==="Std")se++;else{pe++;check("closure.project_edge."+m+"->"+d,Object.hasOwn(g,d));}}
 check("closure.edge_totals",pe===90&&se===5);
 const seen=new Set(),stack=new Set();let cycle=false;function visit(m){if(stack.has(m)){cycle=true;return;}if(seen.has(m)||m==="Std")return;stack.add(m);for(const d of g[m]||[])visit(d);stack.delete(m);seen.add(m);}newMods.forEach(visit);
 check("closure.reachable_acyclic",seen.size===54&&!cycle);
 check("closure.target_order",sourceTargets.every((t,i)=>t.source_imports.every(d=>oldMods.includes(d)||newMods.slice(0,i).includes(d))));
 check("closure.history_preserved",closure.source_history_unchanged===true&&closure.native_acceptance===null&&closure.new_object===null);
 function verifyDelta(name,target,oldFile,wanted){
  const d=parse(name);check("inverse.count."+name,d.groups.length===wanted);
  check("inverse.before_pin."+name,subset(pin(oldFile),d.before));check("inverse.after_pin."+name,subset(pin(target),d.after));
  let out=files[oldFile];for(const [i,x] of d.groups.entries()){check("inverse.before_occurrence."+name+"."+i,count(out,x.before)===x.occurrences);out=out.split(x.before).join(x.after);}
  check("inverse.forward."+name,out===files[target]);let back=files[target];
  for(const [i,x] of d.groups.slice().reverse().entries()){check("inverse.after_occurrence."+name+"."+i,count(back,x.after)===x.occurrences);back=back.split(x.after).join(x.before);}
  check("inverse.reverse."+name,back===files[oldFile]);
 }
 verifyDelta("CONTROLLER_DELTA.json","run_gate.py","original50/run_gate.py",8);
 verifyDelta("WORKFLOW_DELTA.json","WORKFLOW.yml","original50/WORKFLOW.yml",8);
 const cd=parse("CONFIG_DELTA.json"),before={...basePins},after={...pins};delete before.files;delete after.files;let forward=JSON.parse(JSON.stringify(before)),reverse=JSON.parse(JSON.stringify(after));
 check("config.count",cd.groups.length===16);
 for(const [i,x] of cd.groups.entries()){check("config.before."+i,Object.hasOwn(forward,x.key)===x.had_before&&(!x.had_before||eq(forward[x.key],x.before)));if(x.had_after)forward[x.key]=x.after;else delete forward[x.key];}
 for(const [i,x] of cd.groups.slice().reverse().entries()){check("config.after."+i,Object.hasOwn(reverse,x.key)===x.had_after&&(!x.had_after||eq(reverse[x.key],x.after)));if(x.had_before)reverse[x.key]=x.before;else delete reverse[x.key];}
 check("config.forward",eq(forward,after));check("config.reverse",eq(reverse,before));
 const fence=parse("FENCE_AUTHORITY_DELTA.json"),claim=parse("ACTUAL_NATIVE_CLAIM.json").task;
 let early=files["author_history/early/DRAFT_run_gate.py.txt"];for(const x of fence.controller_literal_groups){check("fence.exact_occurrence."+x.before,count(early,x.before)===x.occurrences);early=early.split(x.before).join(x.after);}
 check("fence.only_two_literal_changes",fence.controller_literal_groups.length===2&&early===files["run_gate.py"]&&files["WORKFLOW.yml"]===files["author_history/early/DRAFT_WORKFLOW.yml"]);
 check("fence.exact_snapshot",eq(claim,{taskId:"p196-r64-fourteen-fourth-pruning-fifth-native-51-3-3",agentNumber:64,owner:"bowen",fence:2,expiresAt:1798317861220,status:"active",resultEventId:null,updatedAt:1798316961220})&&pins.native_task_fence===2&&eq(fence.current_claim.task,claim));
 check("fence.history_preserved",fence.historical_claim.task.fence===1&&fence.native_execution===0&&fence.source_edits===0);

 const native=parse("NATIVE_BODY_BINDING.json"),code=files["run_gate.py"],workflow=files["WORKFLOW.yml"],unit=code.slice(code.indexOf(native.begin_marker),code.indexOf(native.end_marker));
 check("native.unit_whole",pin("run_gate.py").sha256===req.approved_code_sha256["run_gate.py"]&&H.fingerprint(unit).bytes===3921&&H.fingerprint(unit).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 const oldCode=files["original50/run_gate.py"],oldUnit=oldCode.slice(oldCode.indexOf(native.begin_marker),oldCode.indexOf(native.end_marker));
 check("native.unit_unchanged",unit===oldUnit);
 check("native.original_limits",eq(pins.limits,limits)&&eq(basePins.limits,limits)&&eq(native.limits,limits));
 check("native.runtime_exact",eq(pins.runtime,basePins.runtime)&&eq(pins.runtime,admission.runtime)&&pins.runtime.actual_runtime_entry_count===5151&&pins.runtime.inventory_entry_count===5145&&pins.runtime.inventory_regular_file_count===4672);
 const rt=parse("runtime_manifest.json");
 check("native.runtime_inventory",rt.files.length===5145&&rt.files.filter(r=>r.type==="file").length===4672&&rt.files.filter(r=>r.type==="symlink"&&!Object.hasOwn(r,"mode")).length===12&&pin("runtime_manifest.json").sha256===pins.runtime.inventory.sha256);
 const critical=[
  'os.environ.get("GITHUB_EVENT_NAME") == "push"','os.environ.get("GITHUB_RUN_ATTEMPT") == "1"',
  'os.environ.get("GITHUB_REF") == "refs/heads/"+BRANCH','pins.get("enabled") is not True',
  'snapshot = restore.restore_accepted_imports','stat.S_IMODE(source.stat().st_mode) == stat.S_IMODE(obj.stat().st_mode) == 0o444',
  'need(set(snapshot) == set(plan)','not any(a == b or a in b.parents or b in a.parents',
  'result = helper.check_state(object_root, plan, objects, frozen, partial)','restore.verify_unchanged(import_root, snapshot)',
  'result["mode_failures"]','helper.verify_runtime_inventory(*runtime_context)',
  'need(result["status"] == "passed"','objects[new_object] = digest(path)',
  'stage(target, "compile"','same_hash = objects[relative_object]','stage(target, "official_replay"',
  'stage(target, "imported_audit"','"-DwarningAsError=true"','"-DautoImplicit=false"','"-DElab.async=false"',
  '"old_source_compilations": 0, "old_replays": 0','"canonical_activation": False',
  'review.get("approved_immutable_input_sha256") == immutable','pins["control_review"] == {"file":"INDEPENDENT_CONTROL_REVIEW.json",'
 ];for(const [i,s] of critical.entries())check("code.critical_guard."+i,code.includes(s),s);
 const evidencePolicy=parse("OUTPUT_AND_PRESERVATION_POLICY.json"),exportModel=parse("PIN_EXPORT_DATA_MODEL.json");
 check("output.projection_counts",evidencePolicy.post_seal_projection_paths.length===21&&new Set(evidencePolicy.post_seal_projection_paths).size===21&&evidencePolicy.exact_new_object_paths.length===3);
 check("output.caps",evidencePolicy.per_file_projection_bytes===16777216&&evidencePolicy.total_projection_bytes===16777216&&workflow.includes("total>16*1024*1024")&&workflow.includes("meta['bytes']<=16*1024*1024"));
 check("output.old_omissions",evidencePolicy.old_objects_omitted_only_from_future_export.length===4&&exportModel.omitted_pin_rows===4&&exportModel.present_pin_rows===2359&&exportModel.all_pin_rows_checked===2363);
 for(const x of evidencePolicy.old_objects_omitted_only_from_future_export)check("output.old_object."+x.packet_path,byPath[x.packet_path]?.bytes===x.bytes&&byPath[x.packet_path]?.git_blob_sha1===x.git_blob_sha1&&pins.files[x.packet_path]===x.sha256&&x.pin_and_provider_validation_required===true);
 check("output.new_objects_in_projection",evidencePolicy.exact_new_object_paths.every(p=>evidencePolicy.post_seal_projection_paths.includes(p)));
 check("output.seal_before_projection",workflow.indexOf("with zipfile.ZipFile(out,'w'")<workflow.indexOf("with zipfile.ZipFile(out,'r'")&&workflow.includes("'kind':'projection_error'")&&workflow.includes("uses: actions/upload-artifact@v4")&&(workflow.match(/if: always\(\)/g)||[]).length===2);
 check("workflow.resources_readonly",workflow.includes("timeout-minutes: 150")&&workflow.includes("contents: read")&&workflow.includes("cancel-in-progress: false")&&!workflow.includes("contents: write"));
 check("workflow.status_propagation",workflow.includes('exit "$P196_GLOBAL39_CONTROLLER_STATUS"'));
 check("workflow.same_scope_route",workflow.includes(pins.proposed_branch)&&workflow.includes(cfg.root)&&workflow.includes(evidencePolicy.upload_artifact_label));
 const final=parse("FINALIZATION_CONTRACT.json");
 check("finalization.exact_mutations",eq(final.allowed_packet_changes,["INDEPENDENT_CONTROL_REVIEW.json","gate_pins.json"])&&eq(final.review_descriptor_exact_keys,["file","sha256"])&&final.source_controller_helpers_limits_runtime_changes===false&&final.body_maps_remain_the_frozen_inactive_candidate_maps===true&&final.root_only_dispatch_and_intake===true);
 check("finalization.workflow_copy",final.workflow_destination===pins.proposed_workflow&&final.workflow_copy_exact_from==="WORKFLOW.yml");
 check("review.requirements",req.required_status==="PASS_FOURTEEN_FOURTH_PRUNING_FIFTH51_SOURCE_CONTROL_REVIEW_INACTIVE"&&eq(req.scope,scope)&&eq(req.limits,limits)&&req.current_file_count===2364&&req.pin_count===2363&&req.immutable_approval_count===2362&&req.code_files.length===5&&eq(req.review_descriptor_keys,["file","sha256"]));
 check("review.code_hashes",eq(req.approved_code_sha256,Object.fromEntries(req.code_files.map(p=>[p,pin(p).sha256]))));
 check("review.inactive",pins.enabled===false&&pins.activation_blockers.length===2&&parse("INDEPENDENT_CONTROL_REVIEW.json").status==="PENDING_GENUINE_CURRENT_INDEPENDENT_CONTROL_REVIEW"&&eq(pins.new_scope,scope));
 check("author.reproduction",evidence.author_reproduction.report_exact===true&&evidence.author_reproduction.checks===14207&&evidence.author_reproduction.failed.length===0&&evidence.author_reproduction.whole_text_inputs===151);
 check("author.saved_report",parse("AUTHOR_DATA_CHECKS.json").records.length===14207&&parse("AUTHOR_DATA_CHECKS.json").check_count===14207&&parse("AUTHOR_DATA_CHECKS.json").failed.length===0);
 check("reading.full_code",evidence.code_reading.early.whole_read===true&&evidence.code_reading.current.full_inverse_verified===true&&evidence.code_reading.concrete_defects.length===0&&eq(evidence.code_reading.execution,zeroActions));
 const failed=checks.filter(c=>!c.pass);
 return {schema:1,status:failed.length?"FAIL_INDEPENDENT_CURRENT_CONTROL_DATA":"PASS_INDEPENDENT_CURRENT_CONTROL_DATA",candidate:cfg,checks,check_count:checks.length,passed:checks.length-failed.length,failed,type_bindings:typeRows,counts:{current_files:rows.length,current_trees:reconstructed.tree_count,whole_text_bodies:151,fresh_whole_reads:85,previous_whole_reuses:66,baseline_bodies:2229,source_graft:59,custody_graft:20,accepted_inputs:51,new_targets:3,stages:9,immutable_approvals:2362,code_hashes:5},actions:zeroActions};
}
