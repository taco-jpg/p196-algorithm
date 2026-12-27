function intake650(H, original, result, plan, core, sources, serializer, context) {
 const checks=[];const ck=(label,pass,detail=null)=>checks.push({label,pass:!!pass,detail});
 const norm=v=>Array.isArray(v)?v.map(norm):(v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v); const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 ck("complete original hash",H.id(original).sha256===context.original.sha256);
 ck("single original request",context.calls===1&&context.original_closed===true);
 ck("actual terminal head/attempt",context.run.id===52155105629&&context.run.head_sha===context.candidate&&context.run.run_attempt===1&&context.run.status==="completed");
 ck("original result is nine-success prefix",result.completed_targets.length===9&&result.builder_call_attempts===10&&result.active_target.position===10&&result.status==="FAILED_OR_INCOMPLETE_BATCH_PREFIX_EVIDENCE_RETAINED");
 ck("fixed cohort is41",plan.targets.length===41);
 ck("exact684 baseline",core.accepted_count===684&&core.pairs.length===684&&result.accepted_catalog_unchanged===684&&result.core_sha256===context.core.sha256);
 ck("exact351 closure",result.selected_accepted_pairs===351&&result.provider_union_pairs===351&&result.closure_sha256===context.closure.sha256);
 ck("reviewed immutable plan",result.plan_sha256===context.plan.sha256);
 ck("all copied inputs and runtime unchanged",result.all351_provider_pairs_runtime_zip_and_receipts_unchanged===true);
 ck("all sources tools and verified prefix unchanged",result.all351_and41_sources_tools_and_verified_prefix_unchanged===true);
 ck("no automatic append",result.automatic_catalog_append===false&&result.root_intake_pending===true);
 ck("same pinned compiler and checker throughout",eq(result.tools_before,result.tools_after)&&result.tools_before.lean.sha256===context.lean&&result.tools_before.checker.sha256===context.checker);
 ck("ten ordered builder attempts",eq(result.builder_targets,plan.targets.slice(0,10).map(x=>x.module)));
 const prior=new Map(core.pairs.map(x=>[x.module,x]));const admitted=[];
 for(let i=0;i<9;i++){
  const x=result.completed_targets[i],t=plan.targets[i],r=x.original_builder_result;
  ck("position "+(i+1)+" exact module",x.position===i+1&&x.module===t.module&&r.module===t.module);
  const id=H.id(sources[t.module]);
  ck(t.module+" exact full source",id.bytes===t.source_bytes&&id.sha256===t.source_sha256&&id.git_blob===t.source_git_blob&&x.source_sha256===id.sha256&&r.source_sha256===id.sha256);
  const imports=[...sources[t.module].matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(v=>v[1]);
  ck(t.module+" imports literal",eq(imports,t.direct_imports));
  ck(t.module+" genuinely new module",!prior.has(t.module));
  ck(t.module+" imports already accepted or same successful prefix",imports.every(n=>!n.startsWith("P196.")||prior.has(n)));
  ck(t.module+" exact job identity",x.new_job.GITHUB_SHA===context.candidate&&x.new_job.GITHUB_RUN_ID==="52155105629"&&x.new_job.GITHUB_RUN_ATTEMPT==="1"&&x.new_job.GITHUB_REF_NAME===context.branch);
  ck(t.module+" succeeded without retry",x.status==="PASS_NEW_TARGET_ORIGINAL_ROOT_INTAKE_PENDING"&&x.automatic_retry===false&&r.passed===true&&r.axiom_audit_passed===true);
  ck(t.module+" unchanged source and inherited input objects",r.source_unchanged===true&&x.accepted_inputs_sources_tools_predecessors_unchanged===true);
  ck(t.module+" exactly strict compiler plus official checker",r.steps.length===2&&r.steps[0].name==="compile"&&r.steps[1].name==="official_kernel_replay"&&r.steps.every(s=>s.exit_code===0));
  ck(t.module+" exact compiler and checker commands",eq(r.steps[0].command,[result.tools_before.lean.path,"-j1","-o",x.object_path,r.source])&&eq(r.steps[1].command,[result.tools_before.checker.path,t.module]));
  ck(t.module+" pinned tool binaries",r.lean_sha256===context.lean&&r.checker_sha256===context.checker);
  ck(t.module+" same emitted object replayed",r.olean_sha256===x.object_sha256&&/^[0-9a-f]{64}$/.test(x.object_sha256)&&x.object_bytes>0&&x.object_path===r.source.replace(/\.lean$/,".olean"));
  const keys=Object.keys(x.axioms).sort(),expected=[...t.expected_audits].sort();
  ck(t.module+" complete exact public audits",eq(keys,expected)&&eq(x.expected_audits,t.expected_audits)&&eq(Object.keys(r.axioms).sort(),expected));
  ck(t.module+" exact audit arrays and only standard axioms",keys.every(n=>eq(x.axioms[n],r.axioms[n])&&x.axioms[n].every(a=>["propext","Quot.sound","Classical.choice"].includes(a))));
  ck(t.module+" original receipt byte reconstruction",H.id(serializer(x)).sha256===x.original_builder_receipt.sha256);
  ck(t.module+" original earlier verified object prefix",eq(x.new_predecessor_objects,result.completed_targets.slice(0,i).map(z=>({module:z.module,object_path:z.object_path,object_sha256:z.object_sha256,object_bytes:z.object_bytes}))));
  const pair={module:t.module,source_sha256:id.sha256,object_sha256:x.object_sha256,imports};
  prior.set(t.module,pair);admitted.push({ordinal:685+i,pair,source:id,object_bytes:x.object_bytes,object_path:x.object_path,receipt_sha256:x.original_builder_receipt.sha256,theorem_body_count:t.theorem_body_count,audits:t.expected_audits,axioms:x.axioms,source_peer:t.source_review});
 }
 const f=result.active_target;
 ck("failed source exactly next planned",f.module===plan.targets[9].module&&f.source_sha256===plan.targets[9].source_sha256);
 ck("failed original has no official replay or acceptance",f.original_builder_result.passed===false&&f.original_builder_result.steps.length===1&&f.original_builder_result.steps[0].name==="compile"&&f.original_builder_result.steps[0].exit_code===1&&!f.object_sha256);
 ck("failed receipt bytes reconstructed",H.id(serializer(f)).sha256===f.original_builder_receipt.sha256);
 ck("out-of-memory message retained",original.includes("INTERNAL PANIC: out of memory"));
 ck("31 subsequent targets unattempted",plan.targets.length-result.builder_call_attempts===31);
 return {schema:"p196-root-native650-original-intake/v1",status:checks.every(x=>x.pass)?"PASS_NINE_SUCCESS_PREFIX_ONLY":"FAIL",checks,counts:{checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},accepted_before:684,accepted_after:693,admitted_count:9,body_count:admitted.reduce((s,x)=>s+x.theorem_body_count,0),public_audit_count:admitted.reduce((s,x)=>s+x.audits.length,0),admitted,failed:{module:f.module,position:10,source_sha256:f.source_sha256,receipt_sha256:f.original_builder_receipt.sha256,compile:f.original_builder_result.steps[0],reason:"INTERNAL PANIC: out of memory; no new object accepted"},remaining_targets:plan.targets.slice(9).map(t=>t.module),authority:context,p196:"UNRESOLVED",first228:"UNRESOLVED",original196_reachability:"UNRESOLVED"};
}
