function intake683(x,H,J) {
 const checks=[], C=(name,pass)=>checks.push({name,pass:!!pass}), eq=(a,b)=>J(a)===J(b);
 const p=x.plan,r=x.result,targets=p.targets, passed=r.completed_targets;
 const e={"run":52455613640,"job":162271995660,"candidate":"2decb68193f6890f54a2fa7107a6874d0d77751f","plan":"0434d8a920784f95d67e610e89b0ea365faafc421d44ab64cd95911687132f19","core":"91216b7842be03efdb92a8218c12e03a19dcfc2b45e7a4aa15f5781e8a927da3","pairs":"1479bbeebe6a5b8f47bec2e7e9a37e9dbd9f257b0d38f9bb3aceb84176d9c94b","donors":"928fe4c6467e8ecb1178e1548971feef2160d8594ad3a20c7e884a847ffc412e","manifest":"936a42e5a526499f96faa36ea664b971b8edae3f75b1b55f61c8658009b553ed"};
 const records=x.log.split("\n").flatMap((line,i)=>{const k=line.indexOf("{");if(k<0)return[];
  try{return[{line:i+1,text:line.slice(k),value:JSON.parse(line.slice(k))}]}catch{return[]}});
 C("exact terminal first run",x.run.id===e.run&&x.run.head_sha===e.candidate&&x.run.status==="completed"&&x.run.conclusion==="failure"&&x.run.run_attempt===1&&x.run.event==="push");
 C("exact terminal original job",x.job.id===e.job&&x.job.status==="completed"&&x.job.conclusion==="failure");
 C("original evidence upload succeeded",x.job.steps.some(s=>s.name==="Preserve the original evidence and reusable objects"&&s.conclusion==="success"));
 C("raw tool decoding exact",x.raw.structuredContent.content===x.log);
 C("exact saved raw envelope",eq(JSON.parse(x.raw_text),x.raw));
 const results=records.filter(v=>v.value.schema==="p196-native683-original/v1");
 C("one bound original result",results.length===1&&eq(results[0].value,r));
 C("literal console projection",results.length===1&&x.projection===results[0].text+"\n");
 C("exact current plan",H.id(x.files["PLAN.json"]).sha256===e.plan&&eq(JSON.parse(x.files["PLAN.json"]),p));
 C("exact accepted754 authority",H.id(x.files["CORE754.json"]).sha256===e.core&&eq(JSON.parse(x.files["CORE754.json"]),x.core)&&x.core.accepted_count===754&&x.core.pairs.length===754);
 C("exact400 selected pairs",H.id(x.files["PAIRS.json"]).sha256===e.pairs&&eq(JSON.parse(x.files["PAIRS.json"]),x.pairs)&&x.pairs.length===400);
 C("exact one-donor authority",H.id(x.files["DONORS.json"]).sha256===e.donors&&eq(JSON.parse(x.files["DONORS.json"]),x.donors));
 C("exact manifest",H.id(x.files["MANIFEST.json"]).sha256===e.manifest);
 C("manifest binds all controls",JSON.parse(x.files["MANIFEST.json"]).files.every(v=>x.files[v.path]!==undefined&&eq(H.id(x.files[v.path]),{bytes:v.bytes,sha256:v.sha256,git_blob:v.git_blob})));
 C("exact activated workflow",H.id(x.workflow).git_blob==="7d45ae484d0f3136a05c8e8f5c40ee853727d508");
 C("accepted tuple identity",x.pairs.every(v=>{const a=x.core.pairs[v.ordinal-1];return a&&["module","source_sha256","object_sha256"].every(k=>a[k]===v[k])&&eq(a.imports,v.imports)}));
 const seen=new Set();let topo=true;for(const v of x.pairs){topo=topo&&!seen.has(v.module)&&v.imports.filter(z=>z.startsWith("P196.")).every(z=>seen.has(z));seen.add(v.module);}
 const coreNames=new Set(x.core.pairs.map(v=>v.module));
 for(const t of targets){topo=topo&&!seen.has(t.module)&&!coreNames.has(t.module)&&t.direct_imports.filter(z=>z.startsWith("P196.")).every(z=>seen.has(z));seen.add(t.module);}
 C("fresh target dependency order",topo);
 C("fixed45-source scope",targets.length===45&&p.target_count===45&&p.theorem_bodies===102&&p.public_audits===102&&p.source_bytes===400254&&eq(r.ordered_targets,targets));
 C("exact native identity",eq(r.new_job,{GITHUB_REF_NAME:p.branch,GITHUB_RUN_ATTEMPT:"1",GITHUB_RUN_ID:String(e.run),GITHUB_SHA:e.candidate}));
 C("three completed targets",r.verified_prefix_count===3&&passed.length===3&&passed.every((v,i)=>v.module===targets[i].module&&v.position===i+1&&v.status==="PASS_NEW_TARGET_COMPILE_REPLAY_EXACT_AUDITS"));
 C("four builder calls in order",r.builder_calls===4&&eq(r.builder_targets,targets.slice(0,4).map(v=>v.module)));
 C("failed fourth and41 untouched successors",r.status==="FAILED_OR_INCOMPLETE_PREFIX_EVIDENCE_RETAINED"&&r.active_target.module===targets[3].module&&eq(r.unattempted_targets,targets.slice(4))&&r.error.type==="SystemExit");
 C("postbinding passed",r.post_bindings_passed===true&&r.accepted_inputs_unchanged===true&&r.all_new_sources_unchanged===true&&r.verified_prefix_unchanged===true&&r.controls_unchanged===true&&r.runtime_tools_and_zip_unchanged===true);
 C("no accepted rebuild replay or old evidence call",["accepted_compile_calls","accepted_replay_calls","old_intake_calls","old_original_log_calls"].every(k=>r[k]===0));
 C("no retry or remote catalog append",r.automatic_retry===false&&r.automatic_catalog_append===false&&r.root_intake_pending===true&&r.accepted_count===754);
 C("400 pairs and801 copied members",r.accepted_pairs===400&&r.selected_pairs===400&&r.copied_members===801&&r.selected_source_object_bytes===x.pairs.reduce((n,v)=>n+v.source_bytes+v.object_bytes,0));
 C("original control pins",r.plan_sha256===e.plan&&r.core_sha256===e.core&&r.pairs_sha256===e.pairs&&r.donors_sha256===e.donors&&r.manifest_sha256===e.manifest);
 C("one byte donor used once",r.download_calls===1&&p.donor_order.length===1&&eq(Object.keys(r.downloads).sort(),p.donor_order.slice().sort())&&p.donor_order.every(k=>eq(r.downloads[k].artifact,x.donors[k])&&r.downloads[k].sha256===x.donors[k].sha256&&r.downloads[k].status==="DOWNLOADED_EXACT_ZIP"));
 C("runtime installation and tools bound",r.installer_exit_code===0&&r.runtime_zip_sha256===p.runtime.sha256&&/^[a-f0-9]{64}$/.test(r.runtime_receipt_sha256)&&["lean","checker"].every(k=>r.tools_after[k].sha256===p.runtime[k+"_sha256"]));
 C("per-target limits unchanged",p.resources.rlimit_as_bytes===8589934592&&p.resources.rlimit_cpu_seconds===1200&&p.resources.subprocess_wall_timeout_seconds===1200&&p.resources.cpu_affinity_slots===1&&p.resources.lean_flag==="-j1"&&p.resources.max_heartbeats===4000000);
 C("four original receipts collected",r.original_builder_receipts.length===4&&r.receipt_collection_errors.length===0&&eq(r.original_builder_receipts.map(v=>v.module),r.builder_targets));
 for(const row of r.original_builder_receipts){C("exact original receipt bytes "+row.module,H.id(x.builder_receipt_texts[row.module]).sha256===row.sha256&&eq(JSON.parse(x.builder_receipt_texts[row.module]),row.receipt));}
 for(let i=0;i<3;i++){
  const t=targets[i],v=passed[i],b=v.verified.receipt,src=x.files[t.source_file],prefix=String(i+755)+" ";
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
 const failed=r.original_builder_receipts[3].receipt;
 C("failed fourth excluded",failed.passed===false&&failed.steps.length===1&&failed.steps[0].name==="compile"&&failed.steps[0].exit_code===1&&failed.source_sha256===targets[3].source_sha256&&!passed.some(v=>v.module===failed.module));
 C("artifact exact run",x.artifact.id===18117830500&&x.artifact.workflow_run.id===e.run&&x.artifact.workflow_run.head_sha===e.candidate&&x.artifact.name==="p196-native683-kernel-high-three-52455613640-1");
 C("artifact digest size",x.artifact.size_in_bytes===902366181&&x.artifact.digest==="sha256:d5b9f12cfd796a0eb53ba6f743e7333cdb5b20119287cb9e1e0e378de0bf45df"&&x.artifact.expired===false);
 const ok=checks.every(v=>v.pass);
 return {schema:"p196-native683-root-prefix-intake/v1",status:ok?"PASS_ADMIT_PREFIX_AS755_TO757":"FAIL_NO_ADMISSION",checks,previous_accepted_count:754,accepted_count:ok?757:754,run:e.run,job:e.job,candidate:e.candidate,
 new_pairs:ok?passed.map((v,i)=>({module:targets[i].module,imports:targets[i].direct_imports,source_sha256:targets[i].source_sha256,object_sha256:v.verified.object.sha256})):[],
 theorem_bodies:ok?6:0,public_audits:ok?6:0,verified_prefix_count:ok?3:0,
 verified_targets:passed.map((v,i)=>({ordinal:755+i,module:v.module,source:v.verified.source,object:v.verified.object,axioms:v.verified.axioms,receipt_sha256:v.verified.receipt_sha256,compile_seconds:v.verified.receipt.steps[0].seconds,kernel_replay_seconds:v.verified.receipt.steps[1].seconds,mathematical_scope:targets[i].mathematical_scope})),
 failed_target:targets[3].module,unattempted_targets:targets.slice(4).map(t=>t.module),raw_identity:H.id(x.raw_text),console_projection_identity:H.id(x.projection),scope:"Three new source/object pairs only. Fourth failed and the remaining forty-one are unattempted. P196, original196 Entry, unrestricted First228 and physical realization remain unresolved."};
}