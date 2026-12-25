function validateAccepted514(packet,support,H) {
const checks=[],C=(id,x)=>checks.push({id,passed:!!x});
const stable=x=>Array.isArray(x)?"["+x.map(stable).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}":JSON.stringify(x);
const eq=(a,b)=>stable(a)===stable(b),f=packet.frozen_files,J=n=>JSON.parse(f[n]),cfg=J("cohort_binding.json"),co=cfg.original38,src=f["intake_reuse514.py"];
const inv=JSON.parse(packet.preparation_files["frozen_inventory_v2.json"]),rows=J("accepted514_manifest.json"),core=J("accepted514_core.json"),old=J("accepted509_core.json"),index=J("accepted514_source_object_index.json");
const gate=J("original38_gate.json"),manifest=J("original38_source_manifest.json"),outcomes=J("original38_outcomes.json"),authority=J("original_completion38_bindings.json"),report=J("independent_acceptance.json"),peer=J("acceptance_validator_peer_review.json"),bindings=J("acceptance_validator_bindings.json");
const rec=support.original_work_records,plan=JSON.parse(rec["plan.json"]),intake=JSON.parse(rec["intake.json"]),oldRows=JSON.parse(rec["accepted509.json"]);
const fields=["module","source_sha256","object_sha256","imports"],project=rs=>rs.map(r=>Object.fromEntries(fields.map(k=>[k,r[k]]))),hex=x=>typeof x==="string"&&/^[a-f0-9]{64}$/.test(x);
C("frozen inventory names",eq(Object.keys(f).sort(),Object.keys(inv.files).sort()));
C("frozen count and total",Object.keys(f).length===inv.file_count&&Object.values(f).reduce((n,t)=>n+H.utf8(t).length,0)===inv.total_bytes);
for(const [n,p] of Object.entries(inv.files))C("frozen bytes "+n,H.utf8(f[n]).length===p.bytes&&H.sha256(f[n])===p.sha256);
C("bootstrap evidence exact closure",eq(Object.keys(cfg.evidence_files).sort(),Object.keys(f).filter(n=>!["cohort_binding.json","intake_reuse514.py"].includes(n)).sort()));
for(const [n,p] of Object.entries(cfg.evidence_files))C("bootstrap pin "+n,H.utf8(f[n]).length===p.bytes&&H.sha256(f[n])===p.sha256);
C("current config literal",src.includes('CONFIG_SHA="'+H.sha256(f["cohort_binding.json"])+'"'));
C("current authority literal",src.includes('ORIGINAL_BINDINGS_SHA="'+H.sha256(f["original_completion38_bindings.json"])+'"')&&cfg.authority_sha256===H.sha256(f["original_completion38_bindings.json"]));
C("scope514 509 41 97 5 13 3 33",eq([cfg.accepted_count,cfg.previous_count,co.selected_modules,co.selected_endpoints,co.passed.length,co.passed_endpoints,co.failed_count,co.blocked_count],[514,509,41,97,5,13,3,33]));
C("single original run job head",co.run_id===51837672214&&co.job_id===160260892811&&co.head_sha==="216911619d10d33b2dd52375322bb3625fb5a84c");
C("original archive provenance",eq(co.artifact,{id:17868812239,sha256:"8e2657ed0dc78e2faa7cdc772889ed962d2eacfbdf8ea6abc88e14022a366c96",bytes:200608910}));
C("zero execution scope",["accepted_objects_to_replay","accepted_proofs_to_compile_in_prepare","archive_reads_in_prepare","restoration_calls_in_prepare"].every(k=>cfg[k]===0)&&cfg.resource_limits_changed===false);
C("exact core pins",H.sha256(f["accepted514_core.json"])===cfg.core514_sha256&&H.sha256(f["accepted509_core.json"])===cfg.core509_sha256);
C("ordered514 core",rows.length===514&&core.pairs.length===514&&eq(project(rows),core.pairs));
C("ordered509 full rich prefix",old.pairs.length===509&&eq(rows.slice(0,509),oldRows)&&eq(project(oldRows),old.pairs));
C("new five exact order",eq(rows.slice(509).map(x=>x.module),co.passed));
C("core original facts",core.previous_accepted_count===509&&core.individual_passes===5&&core.individual_endpoint_audits===13&&core.original_attempt===1&&core.whole_original_gate_passed===false&&core.original_controller_commit===co.head_sha&&core.original_run_id===co.run_id&&core.original_job_id===co.job_id);
C("core original pins",core.original_gate_receipt_sha256===co.gate_sha256&&core.original_intake_sha256===co.intake_sha256&&core.original_plan_sha256===co.plan_sha256&&core.original_artifact_sha256===co.artifact.sha256);
const accepted=new Set(rows.map(r=>r.module)),targets=new Map(gate.targets.map(r=>[r.module,r])),sources=new Map(manifest.targets.map(r=>[r.module,r]));
C("unique514 and no failures",accepted.size===514&&co.failed.concat(co.blocked).every(x=>!accepted.has(x)));
C("index exact514 archive",index.accepted_count===514&&index.pairs.length===514&&index.artifact.id===co.artifact.id&&index.artifact.sha256===co.artifact.sha256&&index.artifact.size_in_bytes===co.artifact.bytes);
const paths=new Set();let bytes=0;
for(let i=0;i<rows.length;i++){
 const r=rows[i],e=index.pairs[i],rel=r.module.replaceAll(".","/");
 C("accepted identity "+r.module,/^P196(?:\.[A-Za-z0-9_]+)+$/.test(r.module)&&r.source_relative===rel+".lean"&&r.object_relative===rel+".olean"&&hex(r.source_sha256)&&hex(r.object_sha256)&&Array.isArray(r.imports));
 C("accepted closure "+r.module,r.imports.every(x=>!x.startsWith("P196.")||accepted.has(x)));
 C("payload order "+r.module,e.module===r.module);
 for(const k of ["source","object"]){const p=e[k],name="new_proof_gate/lean/"+r[k+"_relative"];C("payload pin "+k+" "+r.module,p.member===name&&p.sha256===r[k+"_sha256"]&&Number.isInteger(p.bytes)&&p.bytes>0&&!paths.has(name));paths.add(name);bytes+=p.bytes;}
 if(i>=509){const t=targets.get(r.module),m=sources.get(r.module),a=r.original_acceptance;C("new original pass "+r.module,t.status==="PASSED"&&m.source_sha256===t.source_sha256&&t.source_sha256===r.source_sha256&&t.object_sha256===r.object_sha256&&eq(m.imports,r.imports)&&a.kind==="hosted38_individual_pass"&&a.run_id===co.run_id&&a.job_id===co.job_id&&a.gate_receipt_sha256===co.gate_sha256&&a.builder_receipt_sha256===t.builder_receipt_sha256&&eq(a.endpoints,t.endpoints)&&a.imported_audit_log_sha256===t.imported_endpoint_audit.log_sha256&&eq(a.axioms,t.imported_endpoint_axioms));}
}
C("payload1028 301469792",paths.size===1028&&bytes===301469792);
C("manifest41 97",manifest.targets.length===41&&manifest.targets.reduce((n,r)=>n+r.endpoints.length,0)===97);
C("original gate failed partition",gate.status==="FAILED_INDIVIDUAL_RESULTS_PRESERVED"&&gate.accepted_object_pairs_unchanged===509&&gate.accepted_dependency_compilations_in_this_gate===0&&gate.accepted_dependency_replays===0&&gate.new_objects_checked===5&&gate.endpoint_audits_checked===13&&gate.targets.length===41&&gate.requested_endpoint_audits===97&&eq(gate.failed_modules,co.failed)&&eq(gate.blocked_modules,co.blocked));
C("gate pass and outcome order",eq(gate.targets.filter(r=>r.status==="PASSED").map(r=>r.module),co.passed)&&eq(outcomes.targets.filter(r=>r.accepted).map(r=>r.module),co.passed)&&outcomes.selected===41&&outcomes.passed===5&&outcomes.failed===3&&outcomes.blocked===33&&outcomes.incomplete===0&&outcomes.not_reached===0);
C("gate plan intake",gate.plan_sha256===co.plan_sha256&&gate.intake_receipt_sha256===co.intake_sha256);
for(const [n,p] of Object.entries(cfg.original_work_records))C("actual original metadata "+n,H.sha256(rec[n])===p.sha256&&H.utf8(rec[n]).length===p.bytes);
C("original gate exact text",rec["new_target_gate/receipt.json"]===f["original38_gate.json"]);
C("original plan canonical paths",plan.work===co.original_work_path&&plan.root===co.original_work_path+"/lean");
C("original plan current keys",plan.controller_sha256===co.runner_sha256&&plan.source_commit===co.source_commit&&plan.source_tree===co.source_tree&&plan.target_manifest_sha256===co.source_manifest_sha256&&plan.registry_sha256===co.registry_sha256&&plan.core509_sha256===cfg.core509_sha256&&plan.intake_receipt_sha256===co.intake_sha256);
C("original plan accepted",eq(plan.accepted,oldRows)&&eq(project(plan.accepted),old.pairs)&&plan.accepted_source_compilations===0&&plan.accepted_object_replays===0&&eq(plan.accepted_to_restore,[]));
C("actual intake509",intake.observed_core_sha256===cfg.core509_sha256&&intake.reused_pair_count===509&&intake.accepted_source_compilations===0&&intake.accepted_object_replays===0);
C("unchanged runtime limits",eq(plan.limits,{address_space_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,lean_threads:1})&&eq(intake.limits,plan.limits));
C("actual runtime pins",plan.tools.lean_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&plan.tools.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"&&plan.trusted_build_sha256===H.sha256(f["helpers/build.py"]));
C("baseline adapter config exact",H.sha256(support.baseline_files["intake_reuse509.py"])===cfg.prior_adapter.sha256&&H.sha256(support.baseline_files["cohort_binding.json"])===cfg.prior_adapter.config_sha256);
for(const n of Object.keys(support.baseline_files).filter(n=>n.startsWith("helpers/")))C("unchanged helper "+n,f[n]===support.baseline_files[n]);
C("six unchanged helpers",Object.keys(f).filter(n=>n.startsWith("helpers/")).length===6&&cfg.prior_adapter.helper_files_unchanged===6);
C("report actual original assessment",report.status==="PASS"&&report.check_count===1907&&report.accepted_count===514&&report.previous_pairs_unchanged===509&&report.new_passes===5&&report.new_endpoint_audits===13&&report.failed===3&&report.blocked===33&&report.whole_original_gate_passed===false);
C("report pins",report.accepted_core_sha256===cfg.core514_sha256&&report.accepted_manifest_sha256===cfg.accepted_manifest_sha256&&report.validator_sha256===cfg.executed_validator_sha256&&report.context_sha256===cfg.original_context_sha256&&report.receipt_index_sha256===cfg.receipt_index_sha256);
C("authority accepted partition",authority.accepted_core_sha256===cfg.core514_sha256&&authority.accepted_manifest_sha256===cfg.accepted_manifest_sha256&&eq(authority.passed_modules,co.passed)&&eq(authority.failed_modules,co.failed)&&eq(authority.blocked_modules,co.blocked)&&authority.gate_sha256===co.gate_sha256);
const embedded=/BINDINGS_SHA="([a-f0-9]{64})"/.exec(f["executed_acceptance_validator.py.txt"])[1];
C("executed bindings are exact07e93",H.sha256(f["acceptance_validator_bindings.json"])===embedded&&report.bindings_sha256===embedded&&peer.bindings_sha256===embedded&&authority.assessment.validator_bindings_sha256===embedded);
C("exact report and validator bytes",H.sha256(f["independent_acceptance.json"])===cfg.acceptance_report_sha256&&H.sha256(f["executed_acceptance_validator.py.txt"])===cfg.executed_validator_sha256);
for(const [k,v] of Object.entries(bindings.plan_fixed))C("executed original binding field "+k,eq(plan[k],v));
C("original complete tool binding",eq(plan.tools,bindings.tools));
C("Namespace prepare API",src.includes("def prepare(args):")&&src.includes("work=no_symlink_ancestors(args.work)")&&src.includes("checkpoint=no_symlink_ancestors(args.artifact)"));
C("read_intake and helper aliases",src.includes("def read_intake(work,intake_sha256):")&&src.includes("return rows")&&src.includes("BASE=HERE")&&src.includes("helpers=history_helpers.helpers")&&src.includes("prior=helpers")&&src.includes("original=helpers.original"));
C("pin before helper import",src.indexOf('for _relative,_pin in CONFIG["evidence_files"].items():')<src.indexOf("_spec.loader.exec_module(history_helpers)"));
C("symmetric path overlap and fresh output",src.includes("work!=frozen and work not in frozen.parents and frozen not in work.parents")&&src.includes('require(not work.exists(),"Intake work must be fresh")')&&src.includes("work.mkdir(parents=True,exist_ok=False)"));
C("canonical path and symlink ancestry",src.includes('path.anchor=="/" and ".." not in path.parts')&&src.includes('for p in [path,*path.parents]:')&&src.includes('require(not p.is_symlink(),"Symlink in input/output ancestry")'));
C("internal regular input and exact size",src.includes('path.is_file() and root in path.resolve().parents')&&src.includes('path.stat().st_size==pin["bytes"]')&&src.includes('return pinned(path,pin["sha256"])'));
C("exact original active object set",src.includes('=={r["object_relative"] for r in rows},"Original38 active object inventory differs")'));
C("source imports checked before write",src.indexOf('validate_imports(parser,raw,row["imports"])',src.indexOf("def prepare("))<src.indexOf('put(root/row["source_relative"],raw)'));
C("trusted builder only copied",src.includes('put(work/"trusted_build.py",pinned(HERE/BUILDER_RELATIVE,BUILD_SHA))'));
C("actual input metadata rechecked",src.includes('local_bytes(checkpoint,relative,CONFIG["original_work_records"][relative])==raw'));
C("partial failure evidence",src.includes('"status":"INCOMPLETE"')&&src.includes("except BaseException as exc:")&&src.includes('"status":"FAILED_INTAKE_EVIDENCE_PRESERVED"')&&!/\.(?:unlink|rmdir)\(|rmtree\(/.test(src));
C("no archive network process APIs",!/\b(?:zipfile|tarfile|subprocess|requests|urllib|socket|os\.system)\b|\b(?:restore|gate_targets|run_process|build)\(/.test(src));
C("no proof legacy helper call",!/(?:helpers|prior|original)\.(?:prepare|restore|gate_targets|main|run_process|exact_zip_bytes)\(/.test(src));
C("read_intake rechecks metadata context",src.includes('source_directory_records(work/"evidence/original38")')&&src.includes('check_context(work/"lean",rows,parser)'));
C("intake exact receipt field set",src.includes('set(intake)==set(expected)|{"created_utc","accepted_manifest_sha256","original_source_directory"}'));
C("new acceptance explicitly absent",src.includes('"new_mathematical_credit":False,"target_cohort":None')&&src.includes('"archive_reads":0,"restoration_calls":0'));
const original=arguments[3];
if(original){
 const of=original.frozen_files,oc=JSON.parse(of["cohort_binding.json"]),oa=JSON.parse(of["original_completion38_bindings.json"]);
 const lines=['            and authority["assessment"]["validator_bindings_sha256"]==report["bindings_sha256"]\n','            and report["bindings_sha256"]==CONFIG["evidence_files"]["acceptance_validator_bindings.json"]["sha256"]\n'];
 let before=src.replace(H.sha256(f["cohort_binding.json"]),H.sha256(of["cohort_binding.json"])).replace(H.sha256(f["original_completion38_bindings.json"]),H.sha256(of["original_completion38_bindings.json"]));
 for(const line of lines){C("single new guard "+line.trim(),before.split(line).length===2);before=before.replace(line,"");}
 C("source two guards and two literals inverse exact",before===of["intake_reuse514.py"]);
 C("historical15464 unchanged",f["history/author_source_input_bindings.json"]===of["acceptance_validator_bindings.json"]);
 C("all other frozen bytes unchanged",Object.keys(of).filter(n=>!["intake_reuse514.py","cohort_binding.json","original_completion38_bindings.json","acceptance_validator_bindings.json"].includes(n)).every(n=>of[n]===f[n]));
 const aa=JSON.parse(JSON.stringify(authority));aa.assessment.validator_bindings_sha256=oa.assessment.validator_bindings_sha256;delete aa.assessment.historical_source_input_map_sha256;
 C("authority exact provenance-only delta",eq(aa,oa));
}
return {schema:"p196-accepted514-cap-data-validation/v1",status:checks.every(x=>x.passed)?"PASS":"FAIL",checks,check_count:checks.length,failed:checks.filter(x=>!x.passed),execution_context:"CLOUD_V8_TEXT_AND_PINNED_METADATA_ONLY",adapter_imports:0,intake_calls:0,archive_reads:0,source_object_reads:0,proof_calls:0};
}