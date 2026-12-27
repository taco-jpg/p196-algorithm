function validateNative634(I,H){
const checks=[]; const C=(name,ok)=>{checks.push({name,pass:!!ok});};
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const seteq=(a,b)=>eq([...a].sort(),[...b].sort());
const p=I.plan,b=I.batch,pr=I.provider,rt=I.runtime,run=I.run,a=I.artifacts.artifacts[0];
const candidate="19a6df80587f1c510e4cf27f85e0d285391878c7";
const job={GITHUB_REF_NAME:p.activation_branch,GITHUB_RUN_ATTEMPT:"1",GITHUB_RUN_ID:"52030549422",GITHUB_SHA:candidate};
C("original candidate authenticated by completed241-check actual-tree gate",I.candidate.status==="PASS"&&I.candidate.commit===candidate&&I.candidate.tree==="a9b69470c75e86cd0f29126f57af477a856dba51"&&eq(I.candidate.parents,["1094d26a54f9fa650ec6b1413d8babaf385e964c"])&&I.candidate.checks.length===241&&I.candidate.checks.every(x=>x.pass)&&I.candidate.candidate_workflows===67&&Object.keys(I.candidate.files).length===157);
C("complete733 static gate plus full Cap2935 adopted",I.root_static.status==="PASS"&&I.root_static.checks.length===733&&I.root_static.checks.every(x=>x.pass)&&I.cap_adoption.status==="PASS"&&I.cap_adoption.checks.length===43&&I.cap_adoption.checks.every(x=>x.pass)&&I.cap_report.independent_validation.checks===2935&&I.cap_report.source_correction_required===false);
C("run identity and first original attempt",run.id===52030549422&&run.head_sha===candidate&&run.head_branch===p.activation_branch&&run.run_attempt===1&&run.event==="push");
C("completed failure classified",run.status==="completed"&&run.conclusion==="failure");
C("only one expected original job",I.jobs.jobs.length===1&&I.jobs.jobs[0].id===160875709008&&I.jobs.jobs[0].run_id===run.id&&I.jobs.jobs[0].status==="completed"&&I.jobs.jobs[0].conclusion==="failure");
for(const step of I.jobs.jobs[0].steps)C("job step "+step.number,step.status==="completed"&&step.conclusion===(step.number===6?"failure":"success"));
C("artifact metadata binds exact original",I.artifacts.artifacts.length===1&&a.id===17944036992&&a.name==="p196-native634-phase42-preimages-52030549422-1"&&a.size_in_bytes===1022114576&&a.digest==="sha256:642db9c6df118429ca88e438ce5165e2be60b4d3003f539b363a5a0f5d777833"&&a.workflow_run.id===run.id&&a.workflow_run.head_sha===candidate&&a.expired===false);
C("console closure exact-byte reconstruction",I.reconstruction.status==="PASS_EXACT_CONSOLE_BYTE_RECONSTRUCTION"&&I.reconstruction.original_endpoint_reads===1&&I.reconstruction.original_endpoint_permanently_closed===true&&I.reconstruction.artifact_payload_downloads===0&&I.reconstruction.successful_receipts===3&&I.reconstruction.failed_receipts===1);
C("literal core645",H.sha256(I.core_text)===p.authority.core_sha256&&H.gitBlobOfText(I.core_text,H.utf8)===p.authority.core_git_blob&&I.core.accepted_count===645&&I.core.pairs.length===645);
C("literal target plan",H.sha256(I.plan_text)===b.plan_sha256&&p.targets.length===8);
C("batch hashes",b.core_sha256===p.authority.core_sha256&&b.closure_sha256===p.authority.closure_sha256&&b.provider_catalog_sha256===p.provider_catalog.sha256);
C("batch failure preserved",b.status==="FAILED_OR_INCOMPLETE_BATCH_PREFIX_EVIDENCE_RETAINED"&&b.builder_call_attempts===4&&b.completed_targets.length===3&&b.active_target.position===4);
C("no automatic acceptance",b.accepted_catalog_unchanged===645&&b.automatic_catalog_append===false&&b.root_intake_pending===true);
C("immutable provider and source/tool/prefix checks passed",b.all310_provider_pairs_runtime_zip_and_receipts_unchanged===true&&b.all310_and8_sources_tools_and_verified_prefix_unchanged===true&&eq(b.tools_before,b.tools_after));
C("fixed ordered calls",eq(b.builder_targets,p.targets.slice(0,4).map(t=>t.module)));
C("preflight AST only",I.preflight.status==="PASS_STATIC_INPUTS_AST_AND_REAL_RESOURCES"&&I.preflight.python_ast_only===true&&I.preflight.compiler_calls===0&&I.preflight.checker_calls===0&&I.preflight.project_imports===0&&I.preflight.payload_calls===0);
C("provider exact original633",pr.status==="PASS_BYTE_COPY_ORIGINAL633_SELECTED310_AND_RUNTIME_ONLY"&&pr.artifact_id===17941749672&&pr.artifact_run_id===52027504426&&pr.artifact_head==="daec48b1e631a7fa79a9b517548d2fad3923a981"&&pr.actual_zip_sha256===pr.expected_zip_sha256&&pr.expected_zip_bytes===1019885159&&pr.download_attempts===1&&pr.copied_pairs===310&&pr.copied_source_files===310&&pr.copied_object_files===310&&pr.opened_archive_member_bodies===621&&pr.selected_pair_bytes===226184290&&pr.selected_bytes===786600868);
for(const key of ["compiler_calls","checker_calls","accepted_replays","installer_calls","old_intake_calls","original_log_reads","original_evidence_mutations","runtime_builds","acceptance_assessments"])C("provider zero "+key,pr[key]===0);
C("provider job matches",eq(pr.new_job,job));
C("saved runtime exact",rt.status==="PASS_EXISTING_RUNTIME_RESTORED_WITHOUT_TOOL_EXECUTION"&&rt.zip_sha256===p.runtime.zip_sha256&&rt.zip_bytes===p.runtime.zip_bytes&&rt.installer_sha256===p.runtime.installer_sha256&&rt.provider_receipt_sha256===I.reconstruction.bindings.find(x=>x.path==="copy633_receipt.json").sha256&&rt.installer_python_exit_code===0&&rt.installer_python_attempts===1);
for(const key of ["download_attempts","compiler_calls","checker_calls","accepted_rebuilds","accepted_replays","runtime_builds","acceptance_assessments","accepted_object_reads"])C("runtime zero "+key,rt[key]===0);
C("runtime job matches",eq(rt.new_job,job));
for(const name of ["lean","checker"])C("exact restored "+name,rt[name].path===p.runtime[name]&&rt[name].sha256===p.runtime[name+"_sha256"]);
C("unchanged resource limits",p.resources.rlimit_as_bytes===8589934592&&p.resources.rlimit_cpu_seconds===1200&&p.resources.subprocess_wall_timeout_seconds===1200&&p.resources.lean_threads===1&&p.resources.cpu_affinity_slots===1&&p.resources.max_heartbeats===4000000&&p.resources.guards_changed===false);
const accepted=new Map(I.core.pairs.map(x=>[x.module,x]));const newPairs=[];const summaries=[];
for(let i=0;i<4;i++){
 const t=p.targets[i],r=i<3?b.completed_targets[i]:b.active_target,br=r.original_builder_result,source=I.source_texts[t.module],scan=H.inspectLeanSource(source),clean=H.stripLeanCommentsAndStrings(source);
 C("target"+(i+1)+" exact source",H.sha256(source)===t.source_sha256&&H.utf8(source).length===t.source_bytes&&H.gitBlobOfText(source,H.utf8)===t.source_git_blob);
 C("target"+(i+1)+" exact import/audit interface",eq(scan.imports,t.direct_imports)&&eq(scan.audits,t.expected_audits)&&Object.keys(scan.declarations).length===t.theorem_body_count);
 C("target"+(i+1)+" no proof escape",!/\b(sorry|admit|axiom|unsafe)\b/.test(clean.replace(/#print axioms/g,""))&&!/\bnative_decide\b/.test(clean));
 C("target"+(i+1)+" original attempt identity",r.position===i+1&&r.module===t.module&&r.source_sha256===t.source_sha256&&eq(r.new_job,job)&&r.automatic_retry===false);
 C("target"+(i+1)+" original builder identity",br.module===t.module&&br.source_sha256===t.source_sha256&&br.source_unchanged===true&&br.lean_sha256===p.runtime.lean_sha256&&br.checker_sha256===p.runtime.checker_sha256);
 C("target"+(i+1)+" exact reconstructed receipt",I.reconstruction.bindings.find(x=>x.path==="builder_receipts/"+String(i+1).padStart(2,"0")+"_receipt.json").sha256===r.original_builder_receipt.sha256);
 C("target"+(i+1)+" sufficient available memory",r.memory_available_before_build>=p.resources.pre_build_memory_available_bytes);
 C("target"+(i+1)+" dependencies accepted or same-run prior",t.direct_imports.filter(x=>x.startsWith("P196.")).every(x=>accepted.has(x)));
 C("target"+(i+1)+" predecessor objects exact",eq(r.new_predecessor_objects,b.completed_targets.slice(0,i).map(x=>({module:x.module,object_bytes:x.object_bytes,object_path:x.object_path,object_sha256:x.object_sha256}))));
 const compile=br.steps[0];C("target"+(i+1)+" compile command bound",compile.name==="compile"&&eq(compile.command,[p.runtime.lean,"-j1","-o",br.source.replace(/\.lean$/,".olean"),br.source])&&br.source.endsWith("/"+t.module.replaceAll(".","/")+".lean"));
 if(i<3){
  C("target"+(i+1)+" complete compile/checker",br.steps.length===2&&compile.exit_code===0&&br.steps[1].exit_code===0&&br.steps[1].name==="official_kernel_replay"&&eq(br.steps[1].command,[p.runtime.checker,t.module])&&br.passed===true&&br.axiom_audit_passed===true);
  C("target"+(i+1)+" same emitted object",br.olean_sha256===r.object_sha256&&r.object_path===br.source.replace(/\.lean$/,".olean")&&r.object_bytes>0&&r.accepted_inputs_sources_tools_predecessors_unchanged===true);
  C("target"+(i+1)+" exactly expected axiom audits",eq(r.expected_audits,t.expected_audits)&&seteq(Object.keys(br.axioms),t.expected_audits)&&eq(br.axioms,r.axioms)&&Object.values(br.axioms).every(xs=>xs.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
  const pair={imports:t.direct_imports,module:t.module,object_sha256:r.object_sha256,source_sha256:t.source_sha256};newPairs.push(pair);accepted.set(pair.module,pair);
  summaries.push({ordinal:646+i,position:i+1,module:t.module,source_sha256:t.source_sha256,object_sha256:r.object_sha256,object_bytes:r.object_bytes,audits:t.expected_audits,bodies:t.theorem_body_count,receipt_sha256:r.original_builder_receipt.sha256,compile_seconds:compile.seconds,checker_seconds:br.steps[1].seconds,original_compile_log_sha256:compile.log_sha256});
 }else C("failed target cannot be accepted",br.steps.length===1&&compile.exit_code===1&&br.passed===false&&!br.olean_sha256&&r.status==="FAILED_OR_INCOMPLETE_ORIGINAL_EVIDENCE_RETAINED");
}
C("success counts",summaries.length===3&&summaries.reduce((n,x)=>n+x.audits.length,0)===9&&summaries.reduce((n,x)=>n+x.bodies,0)===11);
const remaining=p.targets.slice(3), closure=new Set(), prior=new Set();
function visit(m){if(!m.startsWith("P196.")||closure.has(m))return;C("remaining accepted dependency "+m,accepted.has(m));if(!accepted.has(m))return;closure.add(m);accepted.get(m).imports.forEach(visit);}
for(const t of remaining){for(const d of t.direct_imports)if(!prior.has(d))visit(d);prior.add(t.module);}
C("remaining exact cohort",remaining.length===5&&remaining.reduce((n,t)=>n+t.expected_audits.length,0)===30);
return {schema:"p196-native634-root-original-intake/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks,failures:checks.filter(x=>!x.pass),new_pairs:newPairs,successful_prefix:summaries,remaining_targets:remaining,remaining_accepted_closure:[...closure].sort()};
}
