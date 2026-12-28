function validate(x,H){
const checks=[];const check=(name,value)=>{checks.push({name,pass:!!value});if(!value)throw Error(name);};const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);const idSame=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;const p=JSON.parse(x.plan),m=JSON.parse(x.manifest),w=JSON.parse(x.wrapper),pm=JSON.parse(x.providerManifest),c=JSON.parse(x.consumer),r=JSON.parse(x.records),core=JSON.parse(x.core),cl=JSON.parse(x.closure),a=JSON.parse(x.audits),old=JSON.parse(x.oldPlan),cr=JSON.parse(x.controlPeer),pr=JSON.parse(x.providerPeer);const zero="0".repeat(64),ph=H.id(x.plan),mh=H.id(x.manifest);
check("fixed_parent",p.base_authority.commit==="f62d08afee324fbf71dd49c8b398caf4625f7f5d"&&p.base_authority.tree==="11dbca8efc095cb63f6b7f6373325382de0c2c3f");
check("fixed_records_literal",same(p.targets,r.targets));
check("target_count19",p.targets.length===19);
check("body_total223",p.targets.reduce((s,t)=>s+t.theorem_body_count,0)===223);
check("audit_total127",p.targets.reduce((s,t)=>s+t.expected_audits.length,0)===127);
check("source_bytes595331",p.targets.reduce((s,t)=>s+t.source_bytes,0)===595331);
check("accepted712_preserved",core.accepted_count===712&&core.pairs.length===712&&p.accepted_catalog_unchanged===712);
const accepted=new Set(core.pairs.map(t=>t.module));check("no_accepted_target",p.targets.every(t=>!accepted.has(t.module)));
check("accepted_712_module_not_replayed",!p.targets.some(t=>t.module.endsWith(".RootEightPhaseFortyThreeSevenEightSixteenElevenFollowing")));
check("core_sha",ph.sha256===x.planSha&&p.authority.core_sha256===H.id(x.core).sha256);
check("closure_identity",p.authority.closure_sha256===H.id(x.closure).sha256&&idSame(cl.current_authority,H.id(x.core)));
check("closure373",cl.accepted_pairs===373&&cl.pairs.length===373&&cl.maximum_ordinal===712);
check("all_resources_literal",same(p.resources,old.resources));
check("no_automatic_acceptance_or_replay",p.acceptance.automatic_catalog_append===false&&p.acceptance.recompile_accepted===false&&p.acceptance.replay_accepted===false&&p.acceptance.existing_gate_or_intake_rerun===false);
check("only_original659_provider",p.providers.length===1&&p.providers[0].id==="original659");
const v=p.providers[0];check("provider_pairs373",v.pairs===373&&v.bytes===310945605);
check("provider_script",v.script===c.script&&idSame(v.source_identity,c.script_identity)&&v.script_sha256===c.script_identity.sha256);
check("provider_receipt_contract_literal",same(v.receipt_expected,c.receipt_expected)&&same(v.runtime_archive,c.runtime_archive)&&same(v.zero_counters,c.zero_counters));
check("provider_manifest_pin",v.input_manifest_sha256===H.id(x.wrapper).sha256&&idSame(w.source_manifest,H.id(x.providerManifest)));
check("provider_wrapper43",w.files.length===43&&Object.keys(pm.files).length===42&&new Set(w.files.map(t=>t.path)).size===43);
for(const [path,pin]of Object.entries(pm.files))check("provider_wrapper:"+path,idSame(w.files.find(t=>t.path===path)||{},pin));
check("provider_manifest_self",idSame(w.files.find(t=>t.path==="INPUT_MANIFEST.json")||{},H.id(x.providerManifest)));
check("provider_ast_list",same(w.python_asts,["copy_original659_selected373.py","historical_inventory_downloader.py"]));
check("control_manifest51",m.files.length===51&&new Set(m.files.map(t=>t.path)).size===51&&!m.files.some(t=>t.path==="controls_manifest.json"));
check("control_ast_list",same(m.python_asts,["run_new_targets.py","restore_runtime36.py","validate_static.py","trusted_build.py","install_runtime36.py","historical_inventory_downloader.py"]));
for(const row of m.files){check("safe_path:"+row.path,!row.path.startsWith("/")&&!row.path.split("/").includes(".."));const s=x.activeContent[row.path];if(s!==undefined)check("literal_payload:"+row.path,idSame(row,H.id(s)));}
for(const t of p.targets)check("target_pin:"+t.position,idSame(m.files.find(z=>z.path===t.source_file)||{},{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob}));
check("all_audit_qualification",same(a.targets,p.targets.map(t=>({position:t.position,module:t.module,expected_audits:t.expected_audits})))&&a.count===127);
check("audit_names_unique",new Set(a.targets.flatMap(t=>t.expected_audits)).size===127);
for(const [name,before,after]of [["runner",x.runnerBefore,x.runnerAfter],["runtime",x.runtimeBefore,x.runtimeAfter]]){check(name+"_one_pin",before.split(zero).length===2&&after===before.replace(zero,ph.sha256));check(name+"_subject_peer",idSame(H.id(before),cr.current_subjects[name]));}
check("workflow_one_pin",x.workflowBefore.split(zero).length===2&&x.workflowAfter===x.workflowBefore.replace(zero,mh.sha256));
check("workflow_subject_peer",idSame(H.id(x.workflowBefore),cr.current_subjects.workflow));
check("preflight_literal",idSame(H.id(x.preflight),cr.current_subjects.preflight));
check("control_peer3616",cr.validation.passed===3616&&cr.validation.failed===0&&cr.source_or_control_corrections.length===0);
check("provider_peer7675",pr.validation.passed===7675&&pr.validation.failed.length===0&&pr.source_correction_requested===false);
check("provider_peer_subjects",idSame(pr.subjects.consumer,H.id(x.consumer))&&idSame(pr.subjects.input_manifest,H.id(x.providerManifest))&&idSame(pr.subjects.source,c.script_identity));
check("single_branch_literal",p.activation_branch==="ci/ffba-middle-fifteen-native660-20261223"&&x.workflowAfter.includes("github.run_attempt == 1")&&x.workflowAfter.includes("cancel-in-progress: false"));
check("unchanged_builder",p.builder.git_blob==="071931f1d2ada2b3ac3506d76347edf5c3494d50"&&p.builder.sha256===old.builder.sha256);
check("proof_guards",p.resources.rlimit_as_bytes===8589934592&&p.resources.rlimit_cpu_seconds===1200&&p.resources.subprocess_wall_timeout_seconds===1200&&p.resources.max_heartbeats===4000000&&p.resources.lean_threads===1);
check("runtime_identical",p.runtime.lean_sha256===old.runtime.lean_sha256&&p.runtime.checker_sha256===old.runtime.checker_sha256&&p.runtime.zip_sha256===old.runtime.zip_sha256);
check("one_saved_artifact_transport",p.runtime.transport.provider_id==="original659"&&p.runtime.transport.additional_downloads===0&&p.runtime.transport.transport_artifact_id===18023340754);
return {schema:"p196-native660-root-final-binding-check/v1",status:"PASS_METADATA_AND_LITERAL_BINDINGS_NATIVE_PENDING",checks,passed:checks.length,failed:0,plan:ph,manifest:mh,accepted_count:712,compiler_calls:0,checker_calls:0,original_endpoint_calls:0,old_intake_calls:0};
}