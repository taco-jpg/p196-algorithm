function verifyZeroTailGate(input,H){
 const f=input.files,pins=JSON.parse(f["gate_pins.json"]),checks=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const canon=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(canon):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]))):x;
 const same=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const check=(id,ok)=>checks.push({id,passed:!!ok});
 const j=n=>JSON.parse(f[n]),hash=s=>H.fingerprint(s);
 const baselinePins=input.baseline_pins,baselineReview=input.baseline_review,rows=input.baseline_rows;
 const currentReview=j("current_source/INDEPENDENT_SOURCE_REVIEW.json"),currentPublic=j("current_source/PUBLIC_TYPES.json");
 const manifest=j("accepted_imports.json"),oldManifest=j("original45/accepted_imports.json");
 const rootAcceptance=j("current_source/authority/QFIVESIX_ROOT_ACCEPTANCE.json"),component=j("QFIVE_ACCEPTED_COMPONENT.json");
 const sourceBodies=j("CURRENT_SOURCE_BODY_BINDINGS.json"),requirements=j("CONTROL_REVIEW_REQUIREMENTS.json");
 const controller=f["run_gate.py"],workflow=f["WORKFLOW.yml"],target=pins.targets[0];
 check("disabled",pins.enabled===false);
 check("pending-control",j("INDEPENDENT_CONTROL_REVIEW.json").status==="PENDING_INDEPENDENT_CONTROL_REVIEW");
 check("current-scope",same(pins.new_scope,{accepted_inputs:46,new_modules:1,new_endpoints:1,native_stages:3}));
 check("unchanged-limits",same(pins.limits,baselinePins.limits));
 check("unchanged-runtime",same(pins.runtime,baselinePins.runtime));
 check("exact-dedicated-task",j("ACTUAL_NATIVE_CLAIM.json").task.taskId==="p196-r64-eight18-zero-tail-native-46-1-1");
 const claim=j("ACTUAL_NATIVE_CLAIM.json").task;
 check("genuine-claim-fence1",claim.agentNumber===64&&claim.owner==="bowen"&&claim.fence===1&&claim.status==="active"&&claim.resultEventId===null&&claim.updatedAt===1798295449485&&claim.expiresAt===1798296349485);
 check("claim-not-live",j("ACTUAL_NATIVE_CLAIM.json").snapshot_is_live_preflight===false);
 check("native-fence1",pins.native_task_fence===1&&controller.includes('and claim["fence"] == pins.get("native_task_fence") == 1'));
 check("fresh-route",pins.proposed_branch==="research/f86-eight18-zero-tail-native-20261225"&&pins.proposed_workflow===".github/workflows/research-f86-eight18-zero-tail-native-20261225.yml");
 check("current-schema-both",controller.includes("SCHEMA = 'p196-r64-eight18-zero-tail-native-v1'")&&workflow.includes("pins.get('schema')!='p196-r64-eight18-zero-tail-native-v1'"));
 check("control-descriptor-only-two",same(Object.keys(pins.control_review).sort(),["file","sha256"]));
 check("genuine-baseline-review-status",baselineReview.status==="PASS_EIGHT18_QFIVESIX45_SOURCE_CONTROL_REVIEW_INACTIVE");
 check("baseline-review-map",same(baselineReview.approved_immutable_input_sha256,Object.fromEntries(Object.entries(baselinePins.files).filter(([k])=>k!=="INDEPENDENT_CONTROL_REVIEW.json"))));
 check("baseline-review-code",Object.entries(baselineReview.approved_code_sha256).every(([k,v])=>baselinePins.files[k]===v));
 check("baseline-review-workflow",baselineReview.approved_workflow_sha256===baselinePins.files["WORKFLOW.yml"]);
 check("baseline-enabled-original",baselinePins.enabled===true&&baselinePins.new_scope.accepted_inputs===45);
 check("1775-original-rows",rows.length===1775&&Object.keys(baselinePins.files).length===1774);
 const preserve=j("BASELINE45_PRESERVATION.json");
 check("exact-original45-tree",preserve.baseline_packet_tree==="74439ae5a0f0c42a273e31a3be7d6256558b131b");
 check("all-original45-rows",preserve.files.length===1775);
 const originalMap=new Map(rows.map(r=>[r.path,r]));
 for(const r of preserve.files){
   const old=originalMap.get(r.original_path);
   check("old45:path:"+r.original_path,!!old&&r.current_path==="original45/"+r.original_path);
   check("old45:identity:"+r.original_path,!!old&&["bytes","sha256","git_blob_sha1","mode"].every(k=>r[k]===old[k]));
   check("old45:pin:"+r.original_path,pins.files[r.current_path]===r.sha256&&r.mode==="100644");
 }
 for(const r of input.reused_rows){
   check("reuse:pin:"+r.path,pins.files[r.path]===r.sha256);
   check("reuse:mode-size-git:"+r.path,r.mode==="100644"&&Number.isSafeInteger(r.bytes)&&r.bytes>=0&&/^[0-9a-f]{40}$/.test(r.git_blob_sha1));
 }
 for(const path of input.core_paths){
   const spec=hash(f[path]);
   check("current:body:"+path,spec.sha256===pins.files[path]);
   check("current:regular-text:"+path,spec.mode==="100644");
 }
 const allPaths=[...input.reused_rows.map(r=>r.path),...input.root_paths];
 check("complete-map-paths",new Set(allPaths).size===allPaths.length&&same(Object.keys(pins.files).sort(),allPaths.filter(x=>x!=="gate_pins.json").sort()));
 check("required-full-map-count",requirements.current_packet_files===allPaths.length&&requirements.required_pin_count===allPaths.length-1&&requirements.required_immutable_approvals===allPaths.length-2);
 check("13-code-hashes",Object.keys(requirements.approved_code_sha256).length===13&&Object.entries(requirements.approved_code_sha256).every(([k,v])=>pins.files[k]===v));
 check("requirements-scope",same(requirements.approved_scope,pins.new_scope)&&same(requirements.approved_limits,pins.limits));
 check("requirements-current-control-status",requirements.required_status==="PASS_EIGHT18_ZEROTAIL46_SOURCE_CONTROL_REVIEW_INACTIVE"&&controller.includes(requirements.required_status));
 check("requirements-workflow",requirements.approved_workflow_sha256===hash(workflow).sha256);
 check("requirements-handoff",requirements.approved_input_handoff_sha256===hash(f["ACCEPTED46_HANDOFF.json"]).sha256);
 function applyDelta(original,groups,reverse){
   let text=original;
   for(const g of reverse?[...groups].reverse():groups){
     const points=g.offsets_before.map((p,i)=>reverse?p+i*(g.after.length-g.before.length):p);
     const before=reverse?g.after:g.before,after=reverse?g.before:g.after;
     for(let i=points.length-1;i>=0;i--){const p=points[i];if(text.slice(p,p+before.length)!==before)throw Error("Delta span mismatch "+g.label);text=text.slice(0,p)+after+text.slice(p+before.length);}
   }
   return text;
 }
 for(const [file,delta,old] of [["run_gate.py","CONTROLLER_DELTA.json",f["original45/run_gate.py"]],["WORKFLOW.yml","WORKFLOW_DELTA.json",f["original45/WORKFLOW.yml"]]]){
   const d=j(delta);
   check("delta:forward:"+file,applyDelta(old,d.groups,false)===f[file]);
   check("delta:inverse:"+file,applyDelta(f[file],d.groups,true)===old);
   check("delta:old-hash:"+file,hash(old).sha256===d.baseline.sha256);
   check("delta:new-hash:"+file,hash(f[file]).sha256===d.current.sha256);
 }
 const cfg=j("CONFIG_DELTA.json"),clean=o=>Object.fromEntries(Object.entries(o).filter(([k])=>k!=="files"));
 let cfgForward=clean(baselinePins),cfgReverse=clean(pins);
 for(const g of cfg.groups){if(g.after_present)cfgForward[g.field]=g.after;else delete cfgForward[g.field];}
 for(const g of [...cfg.groups].reverse()){if(g.before_present)cfgReverse[g.field]=g.before;else delete cfgReverse[g.field];}
 check("config-forward",same(cfgForward,clean(pins)));
 check("config-inverse",same(cfgReverse,clean(baselinePins)));
 const native=s=>s.slice(s.indexOf("        def stage("),s.indexOf('        need(len(record["targets"])'));
 check("native-stage-exact",native(controller)===native(f["original45/run_gate.py"]));
 check("native-stage-hash",hash(native(controller)).bytes===3921&&hash(native(controller)).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 for(const key of ["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py"]){
   check("helper-exact:"+key,f[key]===f["original45/"+key]&&hash(f[key]).sha256===baselinePins.files[key]);
 }
 check("one-native-target",pins.targets.length===1&&target.endpoints.length===1);
 check("three-native-stages",controller.includes('len(record["stages"]) == 3')&&controller.includes('record["native_processes_started"] == 3'));
 check("stop-after-failure",native(controller).includes('raise RuntimeError("Actual stage failure: " + label)'));
 check("whole-root-status-propagates",controller.includes('if result["restored_objects"]["status"] != "passed":\n            result["status"] = "failed"'));
 check("mode-status-propagates",controller.includes('if result["mode_failures"]:\n            result["status"] = "failed"'));
 check("runtime-status-propagates",controller.includes('if result["runtime"]["status"] != "passed":\n                result["status"] = "failed"'));
 check("archived-validator-data-only",controller.includes('baseline.validate_reviewed_baseline45(prior, prior_pins)')&&controller.includes('return baseline.validate_original_authority(prior, prior_pins, helper, restore)')&&!controller.includes("baseline.main(")&&!controller.includes("baseline.preflight("));
 check("all45-records-byte-values-unchanged",same(manifest.imports.slice(0,45),oldManifest.imports));
 check("all-provider-descriptors-unchanged",same(manifest.providers,oldManifest.providers));
 check("manifest46",manifest.imports.length===46&&manifest.enabled===true&&manifest.pending_roots.length===0&&manifest.pending_producers.length===0&&manifest.context_conflicts.length===0);
 check("exact-admitted-row",same(manifest.imports[45],j("current_source/CURRENT_DEPENDENCY_ADMISSION.json").current_accepted)&&same(component.row,manifest.imports[45]));
 check("root-receipt-pin",hash(f["current_source/authority/QFIVESIX_ROOT_ACCEPTANCE.json"]).bytes===23013&&hash(f["current_source/authority/QFIVESIX_ROOT_ACCEPTANCE.json"]).sha256==="77c2d76cc3f08204700a4194a11da43d26aa7f0aa61ea7ceafbf4783e43e9fab");
 check("root-accepted-status",rootAcceptance.status==="ACCEPTED_ORIGINAL_COMPILE_REPLAY_AND_FULL_TYPE_AUDIT");
 check("original-object-custody",same(input.binary_identity,{bytes:611352,sha256:"5f4bb432d64628c38422335e53b6305c11f4b264c28bc98f59b251ee25a41210",git_blob_sha1:"69f92e742c35c25eabf05f4afa63feaeb1097420",mode:"100644"}));
 check("honest-original-artifact-qualification",rootAcceptance.original.artifact_calls_spent===0&&rootAcceptance.original.full_original_zip_custody===false&&component.authority.new_acceptance_or_execution===false);
 for(const role of ["source","object"])check("QFive-provider:"+role,same(component.row[role],rootAcceptance[role]));
 check("QFive-null-trace-key",component.row.original_acceptance.trace_sha256===null&&component.row.original_acceptance.canonical_replay_key===null);
 for(const [role,path]of [["source","accepted_qfive/Source.lean.txt"],["audit","accepted_qfive/FullTypeAudit.lean.txt"]]){const h=hash(f[path]);check("QFive-fullbytes:"+role,h.bytes===rootAcceptance[role].bytes&&h.sha256===rootAcceptance[role].sha256&&h.git_blob_sha1===rootAcceptance[role].git_blob);}
 const originalRun=j("accepted_qfive/run.json"),Q=component.row.module,ep=rootAcceptance.endpoint,expectedSnapshot=Object.fromEntries(oldManifest.imports.map(r=>[r.module.replace(/\./g,"/")+".olean",r.object.sha256]));
 check("original-run-hash",hash(f["accepted_qfive/run.json"]).sha256==="9ef5522c722c66c1d48cdaa00a0c567decccc4f569a97f6ec567304616930709");
 check("original-run-scope",same(originalRun.scope,baselinePins.new_scope)&&originalRun.source_commit===rootAcceptance.original.head&&originalRun.pins_sha256===hash(f["original45/gate_pins.json"]).sha256);
 check("original45-snapshot",same(originalRun.accepted_import_snapshot,expectedSnapshot));
 check("original-runtime",same(originalRun.runtime,pins.runtime));
 check("original-three-stages",originalRun.stages.length===3&&originalRun.native_processes_started===3&&originalRun.native_launch_attempts===3&&originalRun.targets.length===1);
 for(let i=0;i<3;i++){
   const s=originalRun.stages[i],a=rootAcceptance.stages[i],pc=s.postcheck;
   check("original-stage-status:"+i,s.status==="passed"&&s.returncode===0&&s.module===Q&&s.stage===["compile","official_replay","imported_audit"][i]);
   check("original-stage-command:"+i,same(s.command,a.command)&&s.cwd===a.cwd&&s.seconds===a.seconds&&s.log===a.log.path.split("/").at(-1));
   check("original-stage-postcheck:"+i,same(pc,a.postcheck)&&pc.status==="passed"&&pc.accepted_import_count===45&&pc.actual_link_count===45&&pc.failures.length===0&&pc.mode_failures.length===0);
   check("original-stage-snapshot:"+i,same(pc.new_object_hashes,{[Q.replace(/\./g,"/")+".olean"]:rootAcceptance.object.sha256})&&same(pc.restored_objects,{status:"passed",count:45}));
   check("original-stage-runtime:"+i,pc.runtime.status==="passed"&&pc.runtime.actual_entries===5151&&pc.runtime.declared_records===5145&&pc.runtime.missing.length===0&&pc.runtime.extra.length===0&&pc.runtime.changed.length===0&&pc.runtime.expected_records_sha256===pc.runtime.actual_records_sha256&&pc.runtime.manifest_sha256===pins.runtime.inventory.sha256);
 }
 check("original-axioms",same(originalRun.targets[0].endpoint_axioms,{[ep]:["propext","Classical.choice","Quot.sound"]}));
 check("no-old-proof",originalRun.old_source_compilations===0&&originalRun.old_replays===0);
 const oldType=f["accepted_qfive/Source.lean.txt"].split("theorem "+ep.split(".").at(-1))[1].split(" := by")[0];
 const oldAuditType=f["accepted_qfive/FullTypeAudit.lean.txt"].split("\nexample")[1].split(" :=")[0];
 check("accepted-complete-original-types",oldType===rootAcceptance.full_type&&oldAuditType===rootAcceptance.full_literal_type);
 const graph=Object.fromEntries(manifest.imports.map(r=>[r.module,r.imports])),full={...graph,[target.module]:target.source_imports},closure=j("EXACT_SOURCE_CLOSURE.json");
 check("exact47-graph",same(full,closure.graph)&&same(graph,closure.accepted_graph)&&Object.keys(full).length===47);
 check("graph83-5",Object.values(full).flat().filter(n=>n.startsWith("P196.")||n.startsWith("P196Research13.")).length===83&&Object.values(full).flat().filter(n=>n==="Std").length===5);
 let reached=new Set(),active=new Set();function visit(n){if(n==="Std")return;if(!full[n]||active.has(n))throw Error("unbound/cyclic graph");if(reached.has(n))return;active.add(n);full[n].forEach(visit);active.delete(n);reached.add(n);}visit(target.module);
 check("complete-reachable-closure",reached.size===47);
 check("source-review-current",currentReview.schema===1&&currentReview.status==="PASS_UNCOMPILED"&&currentReview.candidate.commit===pins.new_source_commit&&pins.new_source_review_commit==="9ec03067649e5073c4e3742df43bbb266d045694");
 check("source-review-exact-hash",hash(f["current_source/INDEPENDENT_SOURCE_REVIEW.json"]).bytes===25582&&hash(f["current_source/INDEPENDENT_SOURCE_REVIEW.json"]).sha256==="33cf957c0a3e33c385a8190a6c7ba52d49f367a7c466fd25686ec7e62308b5c4");
 check("source-review-full3039",currentReview.static_verification.check_count===3039&&currentReview.static_verification.failed.length===0&&currentReview.current_findings.length===0);
 for(const role of ["source","audit"]){
   const text=f[target[role+"_file"]],h=hash(text);
   check("current-"+role,h.bytes===target[role+"_bytes"]&&h.sha256===target[role+"_sha256"]&&h.sha256===currentReview[role].sha256&&h.git_blob_sha1===currentReview[role].git_blob_sha1);
   check("current-"+role+"-copy",text===f["current_source/"+currentReview[role].file]);
 }
 const literal=f[target.source_file].split("theorem "+target.endpoints[0].split(".").at(-1))[1].split(" := by")[0],auditLiteral=f[target.audit_file].split("\nexample")[1].split(" :=")[0],telescope=literal.split(" :\n")[0];
 check("current-complete-types",literal===currentReview.complete_source_type&&literal===currentPublic.complete_source_type&&auditLiteral===currentReview.complete_literal_audit_type&&auditLiteral===currentPublic.complete_literal_audit_type);
 check("type-initial-LF",literal.startsWith("\n")&&!literal.startsWith("\n\n")&&auditLiteral.startsWith("\n")&&!auditLiteral.startsWith("\n\n"));
 check("original17-14-five",currentReview.original_binders===17&&currentReview.original_premises===14&&currentReview.conclusion_implications===5&&currentReview.new_universal_premises===0);
 check("same-public-telescope",telescope===currentReview.public_telescope&&telescope===auditLiteral.split(" :\n")[0]);
 check("no-source-reproof",!/\b(sorry|admit|native_decide)\b/.test(f[target.source_file]));
 check("retained33-31",same(currentReview.retained_support,{original33:true,refined31:true,deleted_rows:[],no_realization_claim:true}));
 check("zero-tail-trigger",same(currentReview.conditional_tail.trigger,[9,5,9,0])&&same(currentReview.conditional_tail,currentPublic.conditional_tail));
 for(const [prefix,rows]of [["current_source/",sourceBodies.current_rows],["source_history/",sourceBodies.historical_rows]])for(const r of rows){
   const h=hash(f[prefix+r.path]);
   check("source-complete:"+prefix+r.path,["bytes","sha256","git_blob_sha1","mode"].every(k=>h[k]===r[k]));
 }
 check("source-packet-counts",sourceBodies.current_rows.length===30&&sourceBodies.historical_rows.length===86);
 check("source-role-disclosed",j("SOURCE_REVIEW_BINDING.json").prior_source_reviewer_is_current_controls_author===true);
 check("cache-original-providers",workflow.includes(JSON.stringify({source:rootAcceptance.source,object:rootAcceptance.object})));
 check("cache-row45",workflow.includes('matches[0][0] == 45'));
 check("cache-prior-four-preserved",workflow.includes("previous_specs = (SOURCE_EXPECTED, OBJECT_EXPECTED, *TENTH_EXPECTED.values())")&&workflow.includes('"Prior accepted cache payload changed"'));
 check("cache-exclusive-0444",workflow.includes("os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o444"));
 check("cache-six-exact",workflow.includes('before_names | {r["sha256"] for r in QFIVE_EXPECTED.values()}'));
 check("fresh-cache-and-preflight",workflow.indexOf(" --check")<workflow.indexOf("mkdir ")&&workflow.includes("object_unlinked(payloads)"));
 check("outer90-and-scope",workflow.includes("timeout-minutes: 90")&&workflow.includes("exactly one")&&!workflow.includes("timeout-minutes: 150"));
 check("same-workflow-permissions",workflow.includes("permissions:\n  contents: read\n  actions: read")&&workflow.includes("cancel-in-progress: false"));
 check("single-original-export-object",workflow.includes('allowed_objects={"r64-eight18-zero-tail-native/objects/P196/Actual196NongrowthAdjacency/OuterElevenTenEightEighteenQFiveNineZeroTail.olean"}'));
 check("new-source-audit-projection",workflow.includes('"bytes":28048,"sha256":"'+target.source_sha256+'"')&&workflow.includes('"bytes":3769,"sha256":"'+target.audit_sha256+'"'));
 check("after-seal-projection",workflow.indexOf("# Read-only byte projection after the original archive has been sealed.")>workflow.indexOf("with zipfile.ZipFile(out,'w'"));
 const failed=checks.filter(c=>!c.passed);
 return{schema:1,status:failed.length?"FAIL_AUTHOR_DATA":"PASS_AUTHOR_DATA",check_count:checks.length,failed,checks,qualification:"DATA-only authored preparation checks. Current controls await genuine independent Root review; no controller/helper/AST/Lean/model/provider/ref execution. Exact historical baseline body reuse is qualified separately."};
}
