function intakeBound(x,H,J) {
 const checks=[], C=(name,pass)=>checks.push({name,pass:!!pass}), eq=(a,b)=>J(a)===J(b);
 const p=x.plan,r=x.result,targets=p.targets, passed=r.completed_targets;
 const e={"run":52592782679,"job":162738304094,"candidate":"6907a9fcd3c825b4dc227b9b1005470fec23f361","plan":"d75d058409e9475f5fd179fd7c1a439e2e12c56ea9b67124c2024573169a080c","core":"4983e4ec90893bcc47354404bd1b610553ae3fb3a3163fbf493d59aec09a8701","pairs":"a281187203aedbbd9f5d909ea0eafdcccd2db0f25e17aea769c6efe91e6b3bf4","donors":"e57b6f7a4b6d3bcd0a190287c9ee7ccfeb4bb9f2dab842721968269a072da5d7","manifest":"80156a7c02194b6b7f30f91576e59543b749b103d42f607da45eb05422ff9a77","workflow_blob":"a10025bf496e5f4e92c78da94a077d43a10f57aa","native_schema":"p196-native723-original/v1","intake_schema":"p196-native723-bound-prefix-intake/v1","prior_count":849,"pair_count":531,"target_count":72,"bodies":4296,"audits":4296,"source_bytes":3257583,"success_count":23,"failed_exit":"WALL_TIMEOUT_1200","donor_count":1,"artifact_id":18176458784,"artifact_name":"p196-native723-kernel-high-three-52592782679-1","artifact_bytes":1103879740,"artifact_digest":"sha256:b7e8eea1ec889650b200a9b1abb7262b437432626643867cdc02bded047b86c4"};
 const complete=e.success_count===e.target_count,attempted=e.success_count+(complete?0:1);
 const records=x.log.split("\n").flatMap((line,i)=>{const k=line.indexOf("{");if(k<0)return[];
  try{return[{line:i+1,text:line.slice(k),value:JSON.parse(line.slice(k))}]}catch{return[]}});
 C("exact terminal first run",x.run.id===e.run&&x.run.head_sha===e.candidate&&x.run.status==="completed"&&x.run.conclusion===(complete?"success":"failure")&&x.run.run_attempt===1&&x.run.event==="push");
 C("exact terminal original job",x.job.id===e.job&&x.job.status==="completed"&&x.job.conclusion===(complete?"success":"failure"));
 C("original evidence upload succeeded",x.job.steps.some(s=>s.name==="Preserve the original evidence and reusable objects"&&s.conclusion==="success"));
 C("raw tool decoding exact",x.raw.structuredContent.content===x.log);
 C("exact saved raw envelope",eq(JSON.parse(x.raw_text),x.raw));
 const results=records.filter(v=>v.value.schema===e.native_schema);
 C("one bound original result",results.length===1&&eq(results[0].value,r));
 C("literal console projection",results.length===1&&x.projection===results[0].text+"\n");
 C("exact current plan",H.id(x.files["PLAN.json"]).sha256===e.plan&&eq(JSON.parse(x.files["PLAN.json"]),p));
 C("exact accepted authority",H.id(x.files[p.core_file]).sha256===e.core&&eq(JSON.parse(x.files[p.core_file]),x.core)&&x.core.accepted_count===e.prior_count&&x.core.pairs.length===e.prior_count);
 C("exact selected pairs",H.id(x.files["PAIRS.json"]).sha256===e.pairs&&eq(JSON.parse(x.files["PAIRS.json"]),x.pairs)&&x.pairs.length===e.pair_count);
 C("exact donor authority",H.id(x.files["DONORS.json"]).sha256===e.donors&&eq(JSON.parse(x.files["DONORS.json"]),x.donors));
 C("exact manifest",H.id(x.files["MANIFEST.json"]).sha256===e.manifest);
 C("manifest binds all controls",JSON.parse(x.files["MANIFEST.json"]).files.every(v=>x.files[v.path]!==undefined&&eq(H.id(x.files[v.path]),{bytes:v.bytes,sha256:v.sha256,git_blob:v.git_blob})));
 C("exact activated workflow",H.id(x.workflow).git_blob===e.workflow_blob);
 C("accepted tuple identity",x.pairs.every(v=>{const a=x.core.pairs[v.ordinal-1];return a&&["module","source_sha256","object_sha256"].every(k=>a[k]===v[k])&&eq(a.imports,v.imports)}));
 const seen=new Set();let topo=true;for(const v of x.pairs){topo=topo&&!seen.has(v.module)&&v.imports.filter(z=>z.startsWith("P196.")).every(z=>seen.has(z));seen.add(v.module);}
 const coreNames=new Set(x.core.pairs.map(v=>v.module));
 for(const t of targets){topo=topo&&!seen.has(t.module)&&!coreNames.has(t.module)&&t.direct_imports.filter(z=>z.startsWith("P196.")).every(z=>seen.has(z));seen.add(t.module);}
 C("fresh target dependency order",topo);
 C("fixed source scope",targets.length===e.target_count&&p.target_count===e.target_count&&p.theorem_bodies===e.bodies&&p.public_audits===e.audits&&p.source_bytes===e.source_bytes&&eq(r.ordered_targets,targets));
 C("exact native identity",eq(r.new_job,{GITHUB_REF_NAME:p.branch,GITHUB_RUN_ATTEMPT:"1",GITHUB_RUN_ID:String(e.run),GITHUB_SHA:e.candidate}));
 C("exact completed prefix",r.verified_prefix_count===e.success_count&&passed.length===e.success_count&&passed.every((v,i)=>v.module===targets[i].module&&v.position===i+1&&v.status==="PASS_NEW_TARGET_COMPILE_REPLAY_EXACT_AUDITS"));
 C("exact builder calls in order",r.builder_calls===attempted&&eq(r.builder_targets,targets.slice(0,attempted).map(v=>v.module)));
 C("exact terminal disposition",complete ? r.status==="PASS_ORDERED_NEW_TARGETS_COMPILE_REPLAY_EXACT_AUDITS"&&r.active_target===null&&eq(r.unattempted_targets,[])&&r.error==null&&r.accepted_count_after_remote_run===e.prior_count : r.status==="FAILED_OR_INCOMPLETE_PREFIX_EVIDENCE_RETAINED"&&r.active_target.module===targets[e.success_count].module&&eq(r.unattempted_targets,targets.slice(e.success_count+1))&&r.error.type==="SystemExit");
 C("postbinding passed",r.post_bindings_passed===true&&r.accepted_inputs_unchanged===true&&r.all_new_sources_unchanged===true&&r.verified_prefix_unchanged===true&&r.controls_unchanged===true&&r.runtime_tools_and_zip_unchanged===true);
 C("no accepted rebuild replay or old evidence call",["accepted_compile_calls","accepted_replay_calls","old_intake_calls","old_original_log_calls"].every(k=>r[k]===0));
 C("no retry or remote catalog append",r.automatic_retry===false&&r.automatic_catalog_append===false&&r.root_intake_pending===true&&r.accepted_count===e.prior_count);
 C("exact copied pair/member count",r.accepted_pairs===e.pair_count&&r.selected_pairs===e.pair_count&&r.copied_members===2*e.pair_count+1&&r.selected_source_object_bytes===x.pairs.reduce((n,v)=>n+v.source_bytes+v.object_bytes,0));
 C("original control pins",r.plan_sha256===e.plan&&r.core_sha256===e.core&&r.pairs_sha256===e.pairs&&r.donors_sha256===e.donors&&r.manifest_sha256===e.manifest);
 C("each byte donor used once",r.download_calls===e.donor_count&&p.donor_order.length===e.donor_count&&eq(Object.keys(r.downloads).sort(),p.donor_order.slice().sort())&&p.donor_order.every(k=>eq(r.downloads[k].artifact,x.donors[k])&&r.downloads[k].sha256===x.donors[k].sha256&&r.downloads[k].status==="DOWNLOADED_EXACT_ZIP"));
 C("runtime installation and tools bound",r.installer_exit_code===0&&r.runtime_zip_sha256===p.runtime.sha256&&/^[a-f0-9]{64}$/.test(r.runtime_receipt_sha256)&&["lean","checker"].every(k=>r.tools_after[k].sha256===p.runtime[k+"_sha256"]));
 C("per-target limits unchanged",p.resources.rlimit_as_bytes===8589934592&&p.resources.rlimit_cpu_seconds===1200&&p.resources.subprocess_wall_timeout_seconds===1200&&p.resources.cpu_affinity_slots===1&&p.resources.lean_flag==="-j1"&&p.resources.max_heartbeats===4000000);
 C("exact original receipts collected",r.original_builder_receipts.length===attempted&&r.receipt_collection_errors.length===0&&eq(r.original_builder_receipts.map(v=>v.module),r.builder_targets));
 for(const row of r.original_builder_receipts){C("exact original receipt bytes "+row.module,H.id(x.builder_receipt_texts[row.module]).sha256===row.sha256&&eq(JSON.parse(x.builder_receipt_texts[row.module]),row.receipt));}
 for(let i=0;i<e.success_count;i++){
  const t=targets[i],v=passed[i],b=v.verified.receipt,src=x.files[t.source_file],prefix=String(i+e.prior_count+1)+" ";
  const saved=r.original_builder_receipts.find(z=>z.module===t.module);
  C(prefix+"source identity",H.id(src).git_blob===t.source_git_blob&&H.id(src).sha256===t.source_sha256&&H.id(src).bytes===t.source_bytes);
  C(prefix+"source imports and scope",eq([...src.matchAll(/^import[ \t]+([A-Za-z_][A-Za-z_0-9.']*)[ \t]*$/gm)].map(z=>z[1]),t.direct_imports)&&[...src.matchAll(/^(?:private[ \t]+)?theorem[ \t]+/gm)].length===t.theorem_body_count&&[...src.matchAll(/^#print axioms[ \t]+/gm)].length===t.expected_audits.length);
  C(prefix+"proof-token and resource policy",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(src)&&src.includes("set_option maxHeartbeats 4000000")&&src.includes("set_option autoImplicit false"));
  C(prefix+"receipt stable",eq(saved.receipt,b)&&saved.sha256===v.verified.receipt_sha256&&b.module===t.module);
  C(prefix+"builder success",b.passed===true&&b.axiom_audit_passed===true&&b.source_unchanged===true);
  C(prefix+"source and runtime bound",b.source_sha256===t.source_sha256&&b.lean_sha256===p.runtime.lean_sha256&&b.checker_sha256===p.runtime.checker_sha256&&eq(v.verified.source,{bytes:t.source_bytes,sha256:t.source_sha256}));
  C(prefix+"two successful stages",eq(b.steps.map(s=>s.name),["compile","official_kernel_replay"])&&b.steps.every(s=>s.exit_code===0&&s.seconds>=0&&s.seconds<1200));
  C(prefix+"compile command",eq(b.steps[0].command,[p.runtime.lean,"-j1","-o",b.source.replace(/\.lean$/,".olean"),b.source]));
  C(prefix+"same-object official replay",eq(b.steps[1].command,[p.runtime.checker,t.module]));
  C(prefix+"output object bound",v.verified.object.bytes>0&&v.verified.object.sha256===b.olean_sha256&&/^[a-f0-9]{64}$/.test(b.olean_sha256));
  C(prefix+"exact audit names",eq(Object.keys(b.axioms).sort(),t.expected_audits.slice().sort())&&eq(v.verified.axioms,b.axioms));
  C(prefix+"standard axioms only",Object.values(b.axioms).every(a=>a.every(z=>["propext","Classical.choice","Quot.sound"].includes(z))));
  for(const s of b.steps){const z=records.filter(v=>v.value.module===t.module&&v.value.name===s.name);C(prefix+"single exact "+s.name,z.length===1&&eq(Object.fromEntries(Object.entries(z[0].value).filter(([k])=>k!=="module")),s));}
 }
 if(!complete){
 const failed=r.original_builder_receipts[e.success_count].receipt;
 C("failed target excluded",failed.passed===false&&failed.steps.length===1&&failed.steps[0].name==="compile"&&failed.steps[0].exit_code===e.failed_exit&&failed.source_sha256===targets[e.success_count].source_sha256&&!passed.some(v=>v.module===failed.module));
 }else C("all fresh targets verified",e.success_count===e.target_count&&r.original_builder_receipts.every(z=>z.receipt.passed===true));
 C("artifact exact run",x.artifact.id===e.artifact_id&&x.artifact.workflow_run.id===e.run&&x.artifact.workflow_run.head_sha===e.candidate&&x.artifact.name===e.artifact_name);
 C("artifact digest size",x.artifact.size_in_bytes===e.artifact_bytes&&x.artifact.digest===e.artifact_digest&&x.artifact.expired===false);
 const ok=checks.every(v=>v.pass);
 return {schema:e.intake_schema,status:ok?"PASS_ADMIT_VERIFIED_PREFIX":"FAIL_NO_ADMISSION",checks,previous_accepted_count:e.prior_count,accepted_count:ok?e.prior_count+e.success_count:e.prior_count,run:e.run,job:e.job,candidate:e.candidate,
 new_pairs:ok?passed.map((v,i)=>({module:targets[i].module,imports:targets[i].direct_imports,source_sha256:targets[i].source_sha256,object_sha256:v.verified.object.sha256})):[],
 theorem_bodies:ok?targets.slice(0,e.success_count).reduce((n,t)=>n+t.theorem_body_count,0):0,public_audits:ok?targets.slice(0,e.success_count).reduce((n,t)=>n+t.expected_audits.length,0):0,verified_prefix_count:ok?e.success_count:0,
 verified_targets:passed.map((v,i)=>({ordinal:e.prior_count+1+i,module:v.module,source:v.verified.source,object:v.verified.object,axioms:v.verified.axioms,receipt_sha256:v.verified.receipt_sha256,compile_seconds:v.verified.receipt.steps[0].seconds,kernel_replay_seconds:v.verified.receipt.steps[1].seconds,mathematical_scope:targets[i].mathematical_scope})),
 batch_complete:ok&&complete,failed_target:complete?null:targets[e.success_count].module,unattempted_targets:complete?[]:targets.slice(e.success_count+1).map(t=>t.module),raw_identity:H.id(x.raw_text),console_projection_identity:H.id(x.projection),scope:complete?"All fresh targets are admitted only after every bound compile, same-object replay, exact audit and custody check. P196, original196 Entry, unrestricted First228 and physical realization remain unresolved.":"Only the verified prefix is admitted. The failed source and untouched successors are excluded. P196, original196 Entry, unrestricted First228 and physical realization remain unresolved."};
}