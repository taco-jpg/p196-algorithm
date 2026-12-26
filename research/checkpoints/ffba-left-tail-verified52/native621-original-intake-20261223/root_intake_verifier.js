function intake(I,H){
const C=[],ck=(n,v)=>{C.push({name:n,pass:!!v});if(!v)throw Error(n)},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),sort=a=>[...a].sort();
const {r,p,F,P,consoleText,records,receipts,artifact,job}=I,core=JSON.parse(F[P+"core620.json"]),prior=new Map(core.pairs.map(x=>[x.module,x])),newPairs=[];
ck("console bytes SHA and Git",H.utf8(consoleText).length===85529&&H.sha256(consoleText)==="4318cf03e0d21d5b15012d11dadb00185be88febb59541600b02658a1e25a6b3"&&H.gitBlobOfText(consoleText,H.utf8)==="a382b6e903a146c4058422092f614780e17260ed");
ck("console closed",I.consoleLock==="ONCE_SAVED_EXACT_READ_CLOSED");
ck("620 unique accepted tuples",core.accepted_count===620&&core.pairs.length===620&&prior.size===620);
for(const [f,hash] of [["core620.json",r.core_sha256],["target_plan.json",r.plan_sha256],["accepted285_closure.json",r.closure_sha256],["provider_catalog.json",r.provider_catalog_sha256],["trusted_build.py",p.builder.sha256],["run_new_targets.py","c212ee164ca7f5172f7bdcea560a6c02e6a01223bb09ac698f68a3490bfb8fcd"]])ck("exact "+f,H.sha256(F[P+f])===hash);
ck("resource limits",p.resources.rlimit_as_bytes===8589934592&&p.resources.rlimit_cpu_seconds===1200&&p.resources.subprocess_wall_timeout_seconds===1200&&p.resources.lean_threads===1&&p.resources.lean_flag==="-j1"&&p.resources.cpu_affinity_slots===1&&p.resources.max_heartbeats===4000000&&p.resources.guards_changed===false);
ck("33 targets and127 audits",p.targets.length===33&&p.targets.reduce((n,t)=>n+t.expected_audits.length,0)===127);
ck("failed batch exactly3 successes",r.status==="FAILED_OR_INCOMPLETE_BATCH_PREFIX_EVIDENCE_RETAINED"&&r.completed_targets.length===3&&r.builder_call_attempts===4);
ck("attempted order",eq(r.builder_targets,p.targets.slice(0,4).map(t=>t.module)));
ck("no automatic acceptance",r.automatic_catalog_append===false&&r.root_intake_pending===true&&p.acceptance.recompile_accepted===false&&p.acceptance.replay_accepted===false);
ck("285 providers unchanged",r.selected_accepted_pairs===285&&r.provider_union_pairs===285&&r.all285_provider_pairs_runtime_zip_and_receipts_unchanged===true);
ck("sources tools prefix unchanged",r.all285_and33_sources_tools_and_verified_prefix_unchanged===true&&eq(r.tools_before,r.tools_after));
ck("original job terminal and artifact saved",job.id===160729110362&&job.run_id===51984742811&&job.status==="completed"&&job.conclusion==="failure"&&job.steps.some(s=>s.number===7&&s.conclusion==="success"));
ck("artifact exact identity",artifact.id===17926018862&&artifact.size_in_bytes===2941267084&&artifact.digest==="sha256:5048a7b7b03934f999e1af95cdf31bbcaf943f84debc14abada73bdf28e603a8"&&!artifact.expired&&artifact.workflow_run.id===51984742811&&artifact.workflow_run.head_sha==="e6f5ed05b0e50c219984975546a579cf6101062e");
const a=records[0].value,v=records[1].value,u=records[2].value;
ck("static preflight without compiler",a.status==="PASS_STATIC_INPUTS_AST_AND_REAL_RESOURCES"&&a.compiler_calls===0&&a.checker_calls===0&&a.payload_calls===0);
ck("exact285 source/object copies",v.status==="PASS_BYTE_COPY_ORIGINAL616_SELECTED285_AND_RUNTIME_ONLY"&&v.copied_pairs===285&&v.copied_source_files===285&&v.copied_object_files===285&&v.copied_runtime_archives===1);
ck("no accepted rebuild recheck or reintake",v.compiler_calls===0&&v.checker_calls===0&&v.accepted_replays===0&&v.old_intake_calls===0&&v.original_log_reads===0&&v.original616_gate_or_intake_reexecuted===false);
ck("runtime restored without proof execution",u.status==="PASS_EXISTING_RUNTIME_RESTORED_WITHOUT_TOOL_EXECUTION"&&u.compiler_calls===0&&u.checker_calls===0&&u.accepted_rebuilds===0&&u.accepted_replays===0&&u.runtime_builds===0&&u.download_attempts===0);
ck("runtime tool pins",u.lean.sha256===p.runtime.lean_sha256&&u.checker.sha256===p.runtime.checker_sha256&&u.zip_sha256===p.runtime.zip_sha256&&u.zip_bytes===p.runtime.zip_bytes);
const theoremStatements=[];
for(let k=0;k<4;k++){
const t=k<3?r.completed_targets[k]:r.active_target,x=p.targets[k],b=t.original_builder_result,n="target"+(k+1)+": ",src=F[P+x.source_file],s=H.inspectLeanSource(src);
ck(n+"identity",t.position===k+1&&t.module===x.module&&!prior.has(t.module)&&t.automatic_retry===false&&t.accepted_catalog_unchanged===620);
ck(n+"original job",t.new_job.GITHUB_RUN_ID==="51984742811"&&t.new_job.GITHUB_RUN_ATTEMPT==="1"&&t.new_job.GITHUB_SHA==="e6f5ed05b0e50c219984975546a579cf6101062e"&&t.new_job.GITHUB_REF_NAME==="ci/ffba-k7-same-c-c788-20261223");
ck(n+"source bytes hash Git",H.utf8(src).length===x.source_bytes&&H.sha256(src)===x.source_sha256&&H.gitBlobOfText(src,H.utf8)===x.source_git_blob&&t.source_sha256===x.source_sha256);
ck(n+"imports audits body count",eq(s.imports,x.direct_imports)&&eq(s.audits,x.expected_audits)&&Object.keys(s.declarations).length===x.theorem_body_count);
ck(n+"forbidden constructs absent",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(H.stripLeanCommentsAndStrings(src)));
ck(n+"exact adopted source peer",H.sha256(F[P+x.source_review.path])===x.source_review.sha256&&H.utf8(F[P+x.source_review.path]).length===x.source_review.bytes);
ck(n+"ordered accepted dependencies",x.direct_imports.every(m=>!m.startsWith("P196.")||prior.has(m)||newPairs.some(y=>y.module===m)));
ck(n+"original receipt serialization",receipts[k].match&&receipts[k].sha256===t.original_builder_receipt.sha256);
const source="/home/runner/work/_temp/p196_native621_k7_same_c/lean/"+t.module.replaceAll(".","/")+".lean",vp="/home/runner/work/_temp/p196_native621_k7_same_c/lean/verification/"+t.module.replaceAll(".","_")+"/"+b.started_utc+"/";
ck(n+"source snapshot",b.source===source&&b.source_sha256===x.source_sha256&&b.source_unchanged===true&&b.source_snapshot===vp+"source.lean"&&t.original_builder_receipt.path===vp+"receipt.json");
ck(n+"binary tool pins",b.lean_sha256===p.runtime.lean_sha256&&b.checker_sha256===p.runtime.checker_sha256);
ck(n+"real memory guard",t.memory_available_before_build>=p.resources.pre_build_memory_available_bytes);
ck(n+"same run predecessor objects",eq(t.new_predecessor_objects,r.completed_targets.slice(0,k).map(z=>({module:z.module,object_bytes:z.object_bytes,object_path:z.object_path,object_sha256:z.object_sha256}))));
ck(n+"compile exact command",eq(b.steps[0].command,[p.runtime.lean,"-j1","-o",source.replace(/\.lean$/,".olean"),source]));
ck(n+"console compile record",records.some(z=>z.value.module===t.module&&z.value.name==="compile"&&eq(z.value.command,b.steps[0].command)&&z.value.log_sha256===b.steps[0].log_sha256&&z.value.exit_code===b.steps[0].exit_code&&z.value.seconds===b.steps[0].seconds));
if(k<3){
ck(n+"both native stages pass",b.passed===true&&b.axiom_audit_passed===true&&b.steps.length===2&&b.steps.every(z=>z.exit_code===0)&&b.steps[0].name==="compile"&&b.steps[1].name==="official_kernel_replay");
ck(n+"checker command",eq(b.steps[1].command,[p.runtime.checker,t.module]));
ck(n+"console checker",records.some(z=>z.value.module===t.module&&z.value.name==="official_kernel_replay"&&eq(z.value.command,b.steps[1].command)&&z.value.log_sha256===b.steps[1].log_sha256&&z.value.exit_code===0));
ck(n+"object and source unchanged",t.object_sha256===b.olean_sha256&&t.object_bytes>0&&t.object_path===source.replace(/\.lean$/,".olean")&&t.accepted_inputs_sources_tools_predecessors_unchanged===true);
ck(n+"exact audit names",eq(sort(Object.keys(b.axioms)),sort(x.expected_audits))&&eq(b.axioms,t.axioms));
ck(n+"standard axioms only",Object.values(b.axioms).every(z=>z.every(w=>["propext","Classical.choice","Quot.sound"].includes(w))));
ck(n+"elapsed limits",b.steps.every(z=>z.seconds>=0&&z.seconds<1200));
newPairs.push({imports:x.direct_imports,module:x.module,object_sha256:t.object_sha256,source_sha256:t.source_sha256});
theoremStatements.push({module:t.module,source_sha256:t.source_sha256,audits:x.expected_audits,headers:s.declarations});
}else{
ck(n+"failure not accepted",b.passed===false&&b.steps.length===1&&b.steps[0].exit_code===1&&!b.olean_sha256&&t.status==="FAILED_OR_INCOMPLETE_ORIGINAL_EVIDENCE_RETAINED");
ck(n+"878d OOM preserved",t.source_sha256==="878d8c18d691a74ea34251ffa88f6701ad2d262a644a9bc819d3a934ec26a0f6"&&consoleText.includes("INTERNAL PANIC: out of memory")&&b.steps[0].seconds===305.499759819);
}}
ck("ten expected new audits",r.completed_targets.reduce((n,t)=>n+Object.keys(t.axioms).length,0)===10);
const newCore={...core,accepted_count:623,previous_accepted_count:620,previous_core_sha256:r.core_sha256,new_original_batch_receipt_sha256:r.original_result_sha256,new_original_batch_complete:false,new_original_success_prefix_count:3,new_original_run_id:51984742811,pairs:[...core.pairs,...newPairs]};
ck("append only623",newCore.pairs.length===623&&new Set(newCore.pairs.map(x=>x.module)).size===623&&eq(newCore.pairs.slice(0,620),core.pairs));
return {checks:C,newCore,newPairs,theoremStatements};
}
