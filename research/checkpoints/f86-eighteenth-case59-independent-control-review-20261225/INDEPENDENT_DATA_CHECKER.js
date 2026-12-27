"use strict";
function verifyCase59Independent(input,H) {
  const {files,git,coverage,author_report,seal_report}=input;
  const out=[], ck=(id,pass,detail)=>{const r={id,pass:!!pass};if(detail!==undefined)r.detail=detail;out.push(r);};
  const j=p=>JSON.parse(files[p]), eq=(a,b)=>H.canon(a)===H.canon(b);
  const fp=s=>H.fingerprint(s), own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
  const pin=j("gate_pins.json"), req=j("CONTROL_REVIEW_REQUIREMENTS.json"), maps=j("CURRENT_FILE_BINDINGS.json");
  const rows=git.packet.tree.filter(r=>r.type==="blob").map(r=>({path:r.path,mode:r.mode,bytes:r.size,git_blob_sha1:r.sha}));
  const rm=new Map(rows.map(r=>[r.path,r]));
  const declared=maps.rows.slice();
  for(const p of maps.excluded_self_files) declared.push({path:p,...fp(files[p])});
  const dm=new Map(declared.map(r=>[r.path,r]));
  ck("actual-candidate",git.commit.sha==="37d2becedd6edf10264de8d01178f8a08c0bff0a"&&git.commit.tree.sha==="3ed065573cc6b30d7b972957719c536470e5e6c8");
  ck("sole-actual-parent",eq(git.commit.parents.map(x=>x.sha),["edda0507e39385588aff90313a6706a56b956d4f"])&&git.parent.sha==="edda0507e39385588aff90313a6706a56b956d4f");
  ck("actual-recursive-tree",git.packet.sha==="f797a8e07a9e52def5eb61b5f80e5f8712f76a30"&&git.packet.truncated===false&&git.packet.tree.length===4397&&rows.length===3644);
  ck("complete-file-map",declared.length===3644&&dm.size===3644&&rm.size===3644&&eq([...dm.keys()].sort(),[...rm.keys()].sort()));
  ck("self-exclusion-exact",eq(maps.excluded_self_files,["CURRENT_FILE_BINDINGS.json","gate_pins.json","FINAL_MAP_SEAL.json"]));
  for(const r of declared) {
    const a=rm.get(r.path);
    ck("physical:"+r.path,!!a&&a.bytes===r.bytes&&a.mode===r.mode&&a.git_blob_sha1===r.git_blob_sha1&&r.mode==="100644");
    ck("sha-pin:"+r.path,/^[a-f0-9]{64}$/.test(r.sha256)&&(r.path==="gate_pins.json"?!own(pin.files,r.path):pin.files[r.path]===r.sha256));
  }
  ck("all-current-pins",Object.keys(pin.files).length===3643&&eq(Object.keys(pin.files).sort(),rows.filter(x=>x.path!=="gate_pins.json").map(x=>x.path).sort()));
  const localNames=Object.keys(files).sort(),cov=new Map(coverage.map(x=>[x.path,x]));
  ck("complete-whole-read-coverage",localNames.length===75&&coverage.length===75&&cov.size===75);
  for(const p of localNames) {
    const a=fp(files[p]),r=dm.get(p),c=cov.get(p);
    ck("whole:"+p,!!r&&a.bytes===r.bytes&&a.sha256===r.sha256&&a.git_blob_sha1===r.git_blob_sha1&&!!c&&c.bytes===a.bytes&&c.sha256===a.sha256&&c.git_blob_sha1===a.git_blob_sha1);
  }
  const rebuilt=H.buildGitTree(rows,H);
  ck("recomputed-complete-packet",rebuilt.sha===git.packet.sha&&rebuilt.blob_count===3644);
  for(const t of rebuilt.trees){const a=t.path===""?{sha:git.packet.sha}:git.packet.tree.find(x=>x.type==="tree"&&x.path===t.path);ck("actual-tree:"+t.path,!!a&&a.sha===t.sha);}
  ck("three-ancestor-levels",git.ancestors.length===3);
  let nextCurrent=git.commit.tree.sha,nextParent=git.parent.tree.sha;
  for(const [i,l]of git.ancestors.entries()){
    const norm=xs=>xs.map(x=>({path:x.path,mode:x.mode,type:x.type,sha:x.sha,...(x.size===undefined?{}:{size:x.size})})).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
    ck("outside-unchanged:"+i,l.current.sha===nextCurrent&&l.parent.sha===nextParent&&l.current.truncated===false&&l.parent.truncated===false&&eq(norm(l.current.tree.filter(x=>x.path!==l.name)),norm(l.parent.tree.filter(x=>x.path!==l.name))));
    nextCurrent=l.current.tree.find(x=>x.path===l.name)?.sha;nextParent=l.parent.tree.find(x=>x.path===l.name)?.sha;
  }
  ck("ancestor-packet-attachment",nextCurrent===git.packet.sha&&nextParent===git.parent_packet.sha);
  const before=new Map(git.parent_packet.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
  const added=[],changed=[],removed=[];
  for(const r of rows){const p=before.get(r.path);if(!p)added.push(r.path);else if(p.sha!==r.git_blob_sha1||p.mode!==r.mode||p.size!==r.bytes)changed.push(r.path);}
  for(const p of before.keys())if(!rm.has(p))removed.push(p);
  ck("exact-current-delta",before.size===3559&&added.length===85&&eq(changed.sort(),["BASELINE58_PRESERVATION.json","CONTROLLER_DELTA.json","README.md","gate_pins.json","run_gate.py"].sort())&&removed.length===0);
  for(const g of maps.grafts){
    const subset=rows.filter(r=>r.path.startsWith(g.prefix+"/")).map(r=>({...r,path:r.path.slice(g.prefix.length+1)}));
    ck("graft:"+g.prefix,subset.length===g.file_count&&H.buildGitTree(subset,H).sha===g.packet_tree);
  }
  const baseline=j("BASELINE58_PRESERVATION.json"),bp=j("original58/gate_pins.json"),br=j("original58/INDEPENDENT_CONTROL_REVIEW.json");
  ck("exact-original58-authority",baseline.head==="5612974443bd9191dcbc5f43bc05e3c87a273f20"&&baseline.packet_tree==="1674a4b75ca961547330a4408e3d18c21d5d7263"&&baseline.file_count===3373&&baseline.genuine_control_review_commit==="b22d60e9d99faf365c398d714c27ced2e4930f53");
  ck("original58-row-tree",baseline.rows.length===3373&&H.buildGitTree(baseline.rows,H).sha===baseline.packet_tree);
  for(const r of baseline.rows){const a=dm.get("original58/"+r.path);ck("preserved58:"+r.path,!!a&&a.mode===r.mode&&a.bytes===r.bytes&&a.sha256===r.sha256&&a.git_blob_sha1===r.git_blob_sha1);}
  ck("baseline-genuine-status",br.schema===1&&br.status==="PASS_EIGHTEENTH_CARRY_MODULO58_SOURCE_CONTROL_REVIEW_INACTIVE"&&fp(files["original58/INDEPENDENT_CONTROL_REVIEW.json"]).sha256==="e5f3a4d69c10ba24a32523e41c32746f99b68af905b7384d0a1fd35d94e70fe1");
  ck("baseline-original-enabled-and-maps",bp.enabled===true&&Object.keys(bp.files).length===3372&&Object.keys(br.approved_immutable_input_sha256).length===3371&&eq(br.approved_immutable_input_sha256,Object.fromEntries(Object.entries(bp.files).filter(([k])=>k!=="INDEPENDENT_CONTROL_REVIEW.json"))));
  const controller=files["run_gate.py"],workflow=files["WORKFLOW.yml"];
  const d=j("CONTROLLER_DELTA.json"),wd=j("WORKFLOW_DELTA.json");
  function exactTransforms(label,delta,start,end,count){
    ck(label+":count",delta.groups.length===count);
    let x=start;
    for(const [i,g]of delta.groups.entries()){const n=x.split(g.before).length-1;ck(label+":forward-span:"+i,g.before.length>0&&n===(g.occurrences??1));x=x.split(g.before).join(g.after);}
    ck(label+":whole-forward",x===end);
    for(const [i,g]of delta.groups.slice().reverse().entries()){const n=x.split(g.after).length-1;ck(label+":inverse-span:"+i,g.after.length>0&&n===(g.occurrences??1));x=x.split(g.after).join(g.before);}
    ck(label+":whole-inverse",x===start);
  }
  exactTransforms("controller",d,files["original58/run_gate.py"],controller,15);
  exactTransforms("workflow",wd,files["original58/WORKFLOW.yml"],workflow,8);
  const cd=j("CONFIG_DELTA.json");ck("config-eleven-exact-pairs",cd.groups.length===11);
  for(const [i,g]of cd.groups.entries()){
    ck("config-before:"+i,eq(fp(files[g.before_file]),g.before));
    ck("config-after:"+i,eq(fp(files[g.after_file]),g.after));
    const a=j(g.before_file),b=j(g.after_file),keys=[...new Set([...Object.keys(a),...Object.keys(b)])].filter(k=>!eq(a[k],b[k])).sort();
    ck("config-changed-keys:"+i,eq(keys,g.changed_top_level_keys));
  }
  const pd=j("PIN_PROJECTION_DELTA.json"),proj=Object.fromEntries(Object.entries(bp).filter(([k])=>!pd.exclude_exact_fields.includes(k))),currentProj=Object.fromEntries(Object.entries(pin).filter(([k])=>!pd.exclude_exact_fields.includes(k)));
  ck("pin-projection-eighteen",pd.groups.length===18&&eq(currentProj,j("CURRENT_PIN_PROJECTION.json")));
  for(const [i,g]of pd.groups.entries()){ck("pin-old:"+i,g.op==="add"?!own(proj,g.key):eq(proj[g.key],g.before));proj[g.key]=g.after;}
  ck("pin-whole-forward",eq(proj,currentProj));
  for(const g of pd.groups.slice().reverse()){if(g.op==="add")delete proj[g.key];else proj[g.key]=g.before;}
  ck("pin-whole-inverse",eq(proj,Object.fromEntries(Object.entries(bp).filter(([k])=>!pd.exclude_exact_fields.includes(k)))));
  const scope={accepted_inputs:59,new_modules:1,new_endpoints:1,native_stages:3},limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864};
  ck("disabled-scope",pin.enabled===false&&eq(pin.new_scope,scope)&&eq(req.approved_scope,scope));
  ck("fixed-limits",eq(pin.limits,limits)&&eq(req.limits,limits)&&eq(bp.limits,limits));
  ck("pending-not-prefilled",j("INDEPENDENT_CONTROL_REVIEW.json").status==="PENDING_CURRENT_INDEPENDENT_REVIEW"&&j("INDEPENDENT_CONTROL_REVIEW.json").approved_scope===null&&eq(pin.activation_blockers,["genuine_current_independent_control_review_required","Root_live_claim_check_and_exact_finalization_required"]));
  ck("review-exact-descriptor",eq(pin.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:pin.files["INDEPENDENT_CONTROL_REVIEW.json"]}));
  ck("closure-exact-descriptor",eq(pin.closure,{file:"accepted_imports.json",sha256:fp(files["accepted_imports.json"]).sha256,expected_import_count:59}));
  ck("strict-current-code-domain",req.code_files.length===10&&eq(Object.keys(req.approved_code_sha256).sort(),req.code_files.slice().sort()));
  for(const p of req.code_files)ck("approved-code:"+p,req.approved_code_sha256[p]===pin.files[p]&&pin.files[p]===dm.get(p)?.sha256);
  ck("historical-code-domain",controller.includes("baseline.CODE")&&!controller.includes('{n:base_pins["files"][n] for n in CODE}'));
  const claim=j("ACTUAL_NATIVE_CLAIM.json");
  ck("exact-task-snapshot",eq(claim.task,req.current_claim)&&claim.task.taskId==="p196-r64-eighteenth-case-exclusion-native-59-1-1"&&claim.task.agentNumber===64&&claim.task.owner==="bowen"&&claim.task.fence===1&&pin.native_task_fence===1&&claim.task.status==="active"&&claim.task.resultEventId===null&&claim.task.expiresAt-claim.task.updatedAt===900000&&claim.snapshot_is_not_live_authority===true&&claim.root_checks_live_authority_before_activation===true);
  ck("exact-new-route",pin.proposed_branch==="research/f86-eighteenth-case-exclusion-native-20261225"&&pin.proposed_workflow===".github/workflows/research-f86-eighteenth-case-exclusion-native-20261225.yml"&&workflow.includes(pin.proposed_branch)&&controller.includes(pin.proposed_branch));
  const unit=s=>s.slice(s.indexOf("        def stage("),s.indexOf('        need(len(record["targets"])'));
  ck("whole-native-unit-unchanged",unit(controller)===unit(files["original58/run_gate.py"])&&fp(unit(controller)).bytes===3921&&fp(unit(controller)).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
  const fn=(s,n,next)=>s.slice(s.indexOf("def "+n+"("),s.indexOf("\ndef "+next+"("));
  ck("restoration-only-count-delta",fn(controller,"bind_restored","main")===fn(files["original58/run_gate.py"],"bind_restored","main").replace('== 58, "Fifty-eight original inputs were not restored"','== 59, "Fifty-nine original inputs were not restored"'));
  for(const p of ["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","runtime_manifest.json"])ck("unchanged-runtime-helper:"+p,dm.get(p).sha256===dm.get("original58/"+p).sha256&&dm.get(p).git_blob_sha1===dm.get("original58/"+p).git_blob_sha1);
  const runtime=j("runtime_manifest.json"),rt=runtime.files;
  ck("exact-runtime-binding",fp(files["runtime_manifest.json"]).sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"&&eq(pin.runtime,bp.runtime)&&rt.length===5145&&rt.filter(x=>x.type==="file").length===4672&&rt.filter(x=>x.type==="directory").length===461&&rt.filter(x=>x.type==="symlink").length===12);
  ck("runtime-mode-absence-preserved",rt.filter(x=>x.type==="symlink").every(x=>!own(x,"mode"))&&pin.runtime.actual_runtime_entry_count===5151&&pin.runtime.hydrator_parent_count===6&&runtime.p196_compilations===0&&runtime.p196_replays===0);

  const target=j("TARGETS.json").targets[0],ep=j("ENDPOINTS.json").endpoints[0],review=j("case_review/INDEPENDENT_SOURCE_REVIEW.json"),pair=j("case_review/REVIEW_INPUT_BINDINGS.json");
  const authority=pin.source_authorities[target.module],source=files[target.source_file],audit=files[target.audit_file],short=target.endpoints[0].split(".").at(-1),marker="theorem "+short;
  const st=source.split(marker)[1].split(" := by")[0],at=audit.split("\nexample")[1].split(" :=")[0];
  const imports=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
  ck("one-complete-target",pin.targets.length===1&&j("TARGETS.json").targets.length===1&&j("ENDPOINTS.json").endpoints.length===1&&eq(pin.targets,j("TARGETS.json").targets));
  ck("source-complete-fingerprint",fp(source).bytes===96184&&fp(source).sha256==="551ef560de949f5427a2a02ae0771cb27bc34bf829148b4a6b287897b3370f8a"&&fp(source).sha256===target.source_sha256&&fp(source).git_blob_sha1===review.source.git_blob_sha1);
  ck("audit-complete-fingerprint",fp(audit).bytes===13914&&fp(audit).sha256==="9bc62dc72f641381b57726c681dbbd94d5f6d07814e5d985dda587456b58f4d9"&&fp(audit).sha256===target.audit_sha256&&fp(audit).git_blob_sha1===review.audit.git_blob_sha1);
  ck("source-literal-contract",source.split(marker).length===2&&st===ep.literal_type&&st===review.complete_source_type&&st===review.full_type&&ep.full_declaration===marker+st&&fp(st).sha256===ep.literal_type_sha256);
  ck("audit-literal-contract",audit.split("\nexample\n").length===2&&at===ep.audit_literal_type&&at===review.complete_literal_audit_type&&at===review.full_literal_type&&fp(at).sha256===ep.audit_literal_type_sha256);
  ck("exact-telescope-with-initial-LF",ep.public_telescope.startsWith("\n")&&st.startsWith(ep.public_telescope)&&at.startsWith(ep.public_telescope)&&ep.public_telescope===review.public_telescope&&ep.public_telescope===authority.public_telescope_schema);
  const binders=[...ep.public_telescope.matchAll(/\(([^()\n:]+)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/));
  ck("original17-14-five",binders.length===17&&eq(binders,j("TARGETS.json").signature.explicit_argument_names)&&review.original_binders===17&&review.original_premises===14&&review.original_conclusion_implications===5&&ep.explicit_arguments===17&&ep.proof_premises===14&&ep.conclusion_implications===5&&st.slice(ep.public_telescope.length).split("(\n")[0].split("→").length-1===5);
  ck("no-added-public-premises",eq(review.additional_public_premises,[])&&eq(ep.additional_public_premises,[])&&review.native_acceptance===null&&review.new_object===null&&review.compiled===false&&ep.native_acceptance===null);
  ck("actual-source-review-schema",review.schema===1&&review.status==="PASS_UNCOMPILED"&&review.candidate.commit==="47a745402c0fea72bf5bfaea94250811aace412b"&&review.module===target.module&&review.endpoint===target.endpoints[0]&&eq(review.exact_source_scope,{new_modules:1,endpoints:1})&&review.static_verification.check_count===5084&&review.static_verification.failed===0&&eq(pair.candidate,authority.bindings_candidate));
  ck("whole-genuine-source-authority",fp(files[authority.file]).bytes===authority.bytes&&fp(files[authority.file]).sha256===authority.sha256&&fp(files[authority.file]).git_blob_sha1===authority.git_blob_sha1&&fp(files[authority.bindings_file]).bytes===authority.bindings_bytes&&fp(files[authority.bindings_file]).sha256===authority.bindings_sha256&&fp(files[authority.bindings_file]).git_blob_sha1===authority.bindings_git_blob_sha1);
  ck("current-source-imports",eq(imports(source),target.source_imports)&&eq(imports(audit),target.audit_imports)&&eq(target.audit_imports,[target.module]));
  ck("exact-axiom-print-mapping",eq([...source.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]),[short])&&eq([...audit.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]),target.endpoints));
  const auth=j("case_root_authentication/ROOT_SOURCE_AUTHENTICATION.json"),resolution=j("DEPENDENCY_ADMISSION_RESOLUTION.json"),sourceBinding=j("SOURCE_CURRENT_BINDINGS.json");
  ck("genuine-root-source-auth",fp(files["case_root_authentication/ROOT_SOURCE_AUTHENTICATION.json"]).sha256==="60e95004543298e89619efb1822d7bf273f9c4b5120894ee1088135ba071c8c0"&&auth.status==="PASS_ROOT_COMPLETE_SOURCE_AUTHENTICATION"&&auth.candidate.commit===review.candidate.commit&&auth.genuine.commit===authority.review_commit&&auth.compiled===false&&auth.native_acceptance===null&&auth.approved_for_native===false);
  ck("historical-source-scope-preserved",auth.scope.accepted_inputs===57&&auth.scope.pending_inputs===2&&sourceBinding.historical_pending_labels_unchanged===true&&resolution.historical_source_freeze_labels_unchanged===true&&resolution.source_reviews_are_not_native_admission===true&&resolution.current_accepted_input_count===59&&resolution.supplier_native_accepted_now===true&&resolution.root_prefix_acceptance_commit==="d8bffbc9d22b4c529aeb0799afa286e3b28e38ad");
  for(const graft of sourceBinding.grafts)for(const r of graft.rows){const a=dm.get(graft.prefix+"/"+r.path);ck("source-graft:"+graft.prefix+"/"+r.path,!!a&&a.bytes===r.bytes&&a.sha256===r.sha256&&a.git_blob_sha1===r.git_blob_sha1&&a.mode===r.mode);}
  const manifest=j("accepted_imports.json"),oldManifest=j("original58/accepted_imports.json"),component=j("ONE_ACCEPTED_COMPONENT.json"),admission=j("eighteenth_admission/ROOT_NATIVE_ACCEPTANCE.json"),supplier=manifest.imports.at(-1);
  ck("append-one-admitted-input",manifest.imports.length===59&&oldManifest.imports.length===58&&eq(manifest.imports.slice(0,58),oldManifest.imports)&&eq(supplier,component.accepted_record));
  ck("original-record-provider-maps-unchanged",eq(manifest.records,oldManifest.records)&&eq(manifest.providers,oldManifest.providers));
  ck("no-pending-or-reexecuted-inputs",manifest.pending_roots.length===0&&manifest.old_source_compilations===0&&manifest.old_replays===0&&manifest.canonical_key_updates===0&&!manifest.imports.some(r=>r.module===target.module));
  ck("actual-d8bff-admission",fp(files["eighteenth_admission/ROOT_NATIVE_ACCEPTANCE.json"]).sha256==="602885ef3574d22310267f5690bb1c99d1ba0d6fdaf2eb214c414e9b9fdb9990"&&admission.status==="ROOT_ACCEPTED_EXACT_EIGHTEENTH_CARRY_MODULO_NATIVE_ORIGINAL"&&eq(admission.scope,{accepted_inputs_before:58,newly_admitted_modules:1,newly_admitted_full_endpoints:1,admitted_source_context_after:59,native_stages:3})&&component.root_acceptance_commit==="d8bffbc9d22b4c529aeb0799afa286e3b28e38ad");
  ck("actual-admission-typed-zero",admission.additional_public_premises===0&&typeof admission.additional_public_premises==="number"&&eq(review.additional_public_premises,[]));
  ck("accepted-original-object",supplier.object.bytes===8725072&&supplier.object.sha256==="7a0acc21bc0a073102f3e4aa07975d5467702081d188ff696831d50747422411"&&supplier.object.git_blob_sha1==="a4d8337cf3f6da712fdadad1b9d1af91a48ee42a"&&supplier.object.sha256===admission.new_object.sha256&&supplier.object.commit==="e48bb97cb258188291ec7fc0ca1c70918d2192f9");
  ck("raw-and-permission-mode-distinct",supplier.object.original_zip_mode_raw===33188&&supplier.object.original_permission_mode===420&&supplier.object.original_zip_mode===420&&supplier.object.mode==="100644");
  ck("no-new-target-admission",component.target_case_native_acceptance===null&&component.supplier_stages_reexecuted===false&&j("FINAL_STATUS.json").target_native_acceptance===null&&sourceBinding.native_acceptance===null);
  const supplierTypes=j("ACCEPTED_SUPPLIER_FULL_TYPES.json");
  ck("supplier-fulltype-retained",supplierTypes.complete_source_type===admission.complete_source_type&&supplierTypes.complete_literal_audit_type===admission.complete_literal_audit_type&&supplierTypes.public_telescope===admission.public_telescope&&supplierTypes.original_binders===17&&supplierTypes.original_premises===14&&supplierTypes.conclusion_implications===5);
  ck("original-stage-evidence-unchanged",admission.stages.length===3&&eq(admission.stages.map(s=>s.stage),["compile","official_replay","imported_audit"])&&admission.stages.every(s=>s.returncode===0&&s.status==="passed")&&eq(admission.endpoint_axioms,["propext","Classical.choice","Quot.sound"]));
  ck("subset-and-intake-qualifications",admission.actual.original_custody.actual_parents.length===4&&admission.actual.artifact.original_requests===0&&admission.actual.artifact.whole_archive_verified===false&&admission.trace_and_key.trace_sha256===null&&admission.trace_and_key.canonical_replay_key===null);
  const graph=j("EXACT_SOURCE_CLOSURE.json"),nodes=new Set(Object.keys(graph.graph)),importMap=Object.fromEntries(manifest.imports.map(x=>[x.module,x.imports]));
  ck("complete-current-graph",graph.accepted_inputs===59&&graph.new_modules===1&&graph.endpoints===1&&graph.native_stages===3&&graph.total_nodes===60&&graph.project_edges===97&&graph.standard_edges===5&&nodes.size===60&&eq(graph.accepted_graph,importMap)&&eq(graph.target_graph,{[target.module]:target.source_imports})&&eq(graph.graph,{...importMap,[target.module]:target.source_imports}));
  const seen=new Set(),stack=[target.module];while(stack.length){const n=stack.pop();if(seen.has(n))continue;seen.add(n);for(const x of graph.graph[n]||[])if(nodes.has(x))stack.push(x);}
  ck("all-nodes-reachable",seen.size===60&&[...nodes].every(n=>seen.has(n)));
  let projectEdges=0,stdEdges=0;for(const [n,imps]of Object.entries(graph.graph)){ck("graph-edge-domain:"+n,imps.every(x=>nodes.has(x)||x.startsWith("Std")));projectEdges+=imps.filter(x=>nodes.has(x)).length;stdEdges+=imps.filter(x=>!nodes.has(x)).length;}
  ck("edge-counts",projectEdges===97&&stdEdges===5);
  const pending=new Set(),done=new Set();let cycle=false;function visit(n){if(pending.has(n)){cycle=true;return;}if(done.has(n))return;pending.add(n);for(const x of graph.graph[n]||[])if(nodes.has(x))visit(x);pending.delete(n);done.add(n);}visit(target.module);ck("no-import-cycle",!cycle);
  for(const [i,r]of manifest.imports.entries())ck("unique-provider-record:"+i,manifest.imports.filter(x=>x.module===r.module).length===1&&r.source&&r.object&&r.source.sha256&&r.object.sha256);
  const projection=j("CURRENT_PROJECTION_CONTRACT.json");
  ck("nine-current-projection-paths",projection.expected_paths.length===9&&new Set(projection.expected_paths).size===9&&projection.expected_paths.every(p=>workflow.includes(p))&&projection.source.sha256===target.source_sha256&&projection.audit.sha256===target.audit_sha256&&projection.source.bytes===target.source_bytes&&projection.audit.bytes===target.audit_bytes);
  ck("unknown-current-native-fields-remain-null",projection.run_id===null&&projection.job_id===null&&projection.head===null&&projection.object.bytes===null&&projection.object.sha256===null);
  ck("unchanged-bounded-projection",projection.raw_total_bound===16777216&&projection.compressed_total_bound===4194304&&projection.chunk_bytes===24576&&projection.projection_after_sealed_original_zip===true&&projection.original_archive_unmodified===true&&projection.projection_failure_preserves_artifact===true&&projection.new_proof_processes_from_projection===0&&projection.extractor_network_requests===0);
  ck("preservation-before-projection",workflow.indexOf("with zipfile.ZipFile(out,'w',zipfile.ZIP_DEFLATED)")<workflow.indexOf("# Read-only byte projection")&&workflow.includes("Projection failure never changes the sealed artifact or native acceptance.")&&workflow.includes("actions/upload-artifact@v4")&&workflow.split("if: always()").length-1===2);
  ck("read-only-workflow-permissions",workflow.includes("  contents: read")&&workflow.includes("  actions: read")&&!workflow.includes("contents: write")&&workflow.includes("github.run_attempt == 1")&&workflow.includes("timeout-minutes: 150"));
  const boundary=j("NATIVE_BOUNDARY.json");
  ck("strict-native-process-boundary",eq(boundary.scope,scope)&&eq(boundary.ordered_stages,["compile","official_replay","imported_audit"])&&boundary.process_cap===3&&boundary.accepted_inputs_restore_only===59&&boundary.accepted_proof_compilation===0&&boundary.accepted_replay===0&&boundary.version_probes===0&&boundary.canonical_key_updates===0&&boundary.trace_sha256===null&&boundary.canonical_replay_key===null&&boundary.same_compiled_object_for_replay_and_audit===true);
  for(const token of ["-j1","-s65536","-DElab.async=false","-DwarningAsError=true","-DautoImplicit=false"])ck("strict-native-option:"+token,controller.includes(token));
  ck("three-stage-completion-guard",controller.includes('need(len(record["targets"]) == 1 and len(record["stages"]) == 3'));
  ck("native-failure-preservation",controller.includes('record["failure_runtime_postcheck"]')&&controller.includes('record["failure_import_modes"]')&&controller.includes('record["failure_postcheck"]'));
  ck("actual-author-reproduction",author_report.check_count===3878&&author_report.failed===0&&eq(author_report,j("CURRENT_DATA_CHECKS.json"))&&JSON.stringify(author_report,null,2)+"\n"===files["CURRENT_DATA_CHECKS.json"]);
  ck("actual-map-seal-reproduction",seal_report.check_count===7&&seal_report.failed===0&&eq(seal_report,j("FINAL_MAP_SEAL.json").result));
  ck("required-final-approval-schema",req.schema===1&&req.required_status==="PASS_EIGHTEENTH_CASE_EXCLUSION59_SOURCE_CONTROL_REVIEW_INACTIVE"&&req.immutable_approval_count===3642&&req.pin_count===3643&&req.current_file_count===3644&&eq(req.immutable_approval_excludes_only,["INDEPENDENT_CONTROL_REVIEW.json"])&&req.current_gate_author==="Cap"&&req.current_independent_reviewer==="Audit");
  ck("finalizer-guard-exact-maps",controller.includes('review.get("approved_immutable_input_sha256") == immutable')&&controller.includes('review.get("approved_code_sha256") == {n:files[n] for n in CODE}')&&controller.includes('review.get("approved_workflow_sha256") == files["WORKFLOW.yml"]')&&controller.includes('review.get("approved_input_handoff_sha256") == files["ACCEPTED59_HANDOFF.json"]'));
  return {schema:1,status:out.every(r=>r.pass)?"PASS_INDEPENDENT_CASE59_CURRENT_CONTROL_DATA":"FAIL_INDEPENDENT_CASE59_CURRENT_CONTROL_DATA",candidate_commit:git.commit.sha,check_count:out.length,failed:out.filter(r=>!r.pass),records:out,execution:{pure_data_only:true,controller:0,python_ast:0,project_helpers:0,lean:0,model:0,native:0,original_endpoint_requests:0,refs:0},qualification:"Current inactive controls review. Historical original evidence and source reviews are authenticated/reused; no original native suite or codec fixture suite was repeated and no fresh old binary read or whole-ZIP inflation is inferred."};
}
