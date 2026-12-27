function intake649(x,H){
const s=x.summary,rows=[],ck=(id,v)=>rows.push({id,pass:!!v}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),admitted=[],avail=new Set(x.core.pairs.map(p=>p.module));
ck("one-closed-original",x.once&&x.closed&&x.readback&&eq(H.id(x.original),x.originalId));
ck("terminal-job",x.run.id===52146874917&&x.run.run_attempt===1&&x.run.status==="completed"&&x.run.conclusion==="failure"&&x.run.head_sha==="61dea6fa3ac03fcddb709689cb3efe51a3584380"&&x.job.id===161248466365&&x.job.run_id===x.run.id&&x.job.status==="completed");
ck("680-core",x.core.accepted_count===680&&avail.size===680&&x.core.pairs.length===680&&H.id(x.coreText).sha256===s.core_sha256);
ck("exact-plan",H.id(x.planText).sha256===s.plan_sha256&&x.plan.targets.length===45);
ck("exact347-closure",H.id(x.closureText).sha256===s.closure_sha256&&s.selected_accepted_pairs===347&&s.provider_union_pairs===347);
ck("four-prefix-five-attempts",s.completed_targets.length===4&&s.builder_call_attempts===5&&s.active_target.position===5&&eq(s.builder_targets,x.plan.targets.slice(0,5).map(t=>t.module)));
ck("exact-console-projection",eq(s,JSON.parse(x.batchLine))&&x.stripped.split("\n").includes(x.batchLine));
for(let i=0;i<4;i++){
const p=x.plan.targets[i],d=s.completed_targets[i],r=d.original_builder_result,src=x.sources[p.module],id=H.id(src),q="target"+(i+1)+":";
ck(q+"source",id.git_blob===p.source_git_blob&&id.sha256===p.source_sha256&&id.bytes===p.source_bytes&&r.source_sha256===p.source_sha256&&d.source_sha256===p.source_sha256&&r.source_unchanged);
ck(q+"module",d.position===i+1&&d.module===p.module&&r.module===p.module&&d.status==="PASS_NEW_TARGET_ORIGINAL_ROOT_INTAKE_PENDING"&&!avail.has(p.module));
ck(q+"imports",p.direct_imports.filter(m=>m.startsWith("P196.")).every(m=>avail.has(m))&&eq(src.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7).trim()),p.direct_imports));
ck(q+"audit-list",eq(src.split("\n").filter(l=>l.startsWith("#print axioms ")).map(l=>l.slice(14).trim()),p.expected_audits)&&eq(d.expected_audits,p.expected_audits)&&eq(Object.keys(r.axioms).sort(),[...p.expected_audits].sort()));
for(const n of p.expected_audits)ck(q+n,Array.isArray(r.axioms[n])&&r.axioms[n].every(a=>["propext","Quot.sound","Classical.choice"].includes(a))&&eq(r.axioms[n],d.axioms[n]));
ck(q+"success",r.passed===true&&r.axiom_audit_passed===true&&r.steps.length===2&&r.steps.every(z=>z.exit_code===0));
ck(q+"compiler",r.steps[0].name==="compile"&&eq(r.steps[0].command,["/dev/shm/p196-native-runtime36/lean4/bin/lean","-j1","-o",d.object_path,r.source]));
ck(q+"official-checker",r.steps[1].name==="official_kernel_replay"&&eq(r.steps[1].command,["/dev/shm/p196-native-runtime36/checker/.lake/build/bin/lean4checker",p.module]));
ck(q+"tools",r.lean_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&r.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
ck(q+"same-object",r.olean_sha256===d.object_sha256&&d.object_bytes>0);
ck(q+"job",d.new_job.GITHUB_RUN_ID===String(x.run.id)&&d.new_job.GITHUB_RUN_ATTEMPT==="1"&&d.new_job.GITHUB_SHA===x.run.head_sha&&d.new_job.GITHUB_REF_NAME===x.run.head_branch);
ck(q+"preserved",d.accepted_inputs_sources_tools_predecessors_unchanged===true&&d.accepted_catalog_unchanged===680&&d.selected_accepted_pairs===347&&d.automatic_retry===false&&p.source_review.complete_report_retained===true);
ck(q+"prefix",eq(d.new_predecessor_objects,s.completed_targets.slice(0,i).map(z=>({module:z.module,object_bytes:z.object_bytes,object_path:z.object_path,object_sha256:z.object_sha256}))));
const e=x.echoes.find(z=>z.module===p.module);ck(q+"echo",e?.passed===true&&eq(Object.keys(e?.axioms||{}).sort(),Object.keys(r.axioms).sort())&&Object.keys(r.axioms).every(n=>eq(e.axioms[n],r.axioms[n]))&&e?.receipt===d.original_builder_receipt.path);
const tuple={imports:p.direct_imports,module:p.module,object_sha256:d.object_sha256,source_sha256:p.source_sha256};
admitted.push({ordinal:681+i,tuple,source_actual:p.source_git_blob,source_bytes:p.source_bytes,object_bytes:d.object_bytes,theorem_bodies:p.theorem_body_count,audits:p.expected_audits,original_receipt:d.original_builder_receipt});avail.add(p.module);
}
const f=s.active_target,p=x.plan.targets[4];
ck("failure-not-admitted",f.module===p.module&&f.source_sha256===p.source_sha256&&!avail.has(f.module)&&f.original_builder_result.passed===false&&f.original_builder_result.steps.length===1&&f.original_builder_result.steps[0].exit_code===1);
ck("preserved-batch",s.all347_and45_sources_tools_and_verified_prefix_unchanged===true&&s.all347_provider_pairs_runtime_zip_and_receipts_unchanged===true&&eq(s.tools_before,s.tools_after)&&s.automatic_catalog_append===false&&f.automatic_retry===false);
ck("provider",x.provider.status==="PASS_BYTE_COPY_ORIGINAL648_SELECTED347_AND_RUNTIME_ONLY"&&x.provider.copied_pairs===347&&["compiler_calls","checker_calls","accepted_replays","original_log_reads"].every(k=>x.provider[k]===0));
ck("runtime",x.runtime.status==="PASS_EXISTING_RUNTIME_RESTORED_WITHOUT_TOOL_EXECUTION"&&["compiler_calls","checker_calls","download_attempts","accepted_replays","accepted_rebuilds"].every(k=>x.runtime[k]===0));
ck("artifact",x.artifact.id===17991270946&&x.artifact.workflow_run.head_sha===x.run.head_sha&&x.artifact.workflow_run.id===x.run.id&&x.artifact.size_in_bytes===1238610005&&x.artifact.digest==="sha256:833101cd629e3e4aa1cd90b7f125c31794960b46f30a0d899315bf5d925a045c"&&x.artifact.expired===false);
ck("42-bodies26-audits",admitted.reduce((n,z)=>n+z.theorem_bodies,0)===42&&admitted.reduce((n,z)=>n+z.audits.length,0)===26);
return {schema:"p196-root-original649-intake/v1",status:rows.every(z=>z.pass)?"PASS_FOUR_NEW_COMPILED_KERNEL_CHECKED_PREFIX":"FAIL_INTAKE",checks:rows.length,passed:rows.filter(z=>z.pass).length,failed:rows.filter(z=>!z.pass).length,rows,previous_accepted:680,admitted_count:4,admitted,original:x.originalId,run:x.run.id,job:x.job.id,candidate:x.run.head_sha,failed_module:f.module,unattempted_targets:40,whole_batch_success:false,original_endpoint:"CLOSED_AFTER_ONE_ACQUISITION",artifact:x.artifact,limits:"Saved console successful-prefix receipts. Artifact result digest differs from console serialization. No accepted proof was rebuilt or replayed."};
}
