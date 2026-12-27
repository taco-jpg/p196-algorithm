(function(H,x){
 const checks=[];const C=(name,pass)=>checks.push({name,pass:!!pass});const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),r=x.batch,p=x.plan,all=[...r.completed_targets,r.active_target],savedCore=new Map(x.core.pairs.map((v,i)=>[v.module,{...v,ordinal:i+1}]));
 C("one terminal original acquisition permanently closed",x.calls===1&&x.closed===true&&x.originalClosure.original_endpoint_calls===1&&x.originalClosure.permanently_closed===true);
 C("full raw response identity",eq(H.id(x.raw),x.originalClosure.full_raw_tool_response));
 C("full decoded log identity",eq(H.id(x.log),x.originalClosure.exact_decoded_log));
 C("run655 exact head attempt terminal",x.run.id===52184156045&&x.run.run_attempt===1&&x.run.status==="completed"&&x.run.conclusion==="failure"&&x.run.head_sha==="129cdfb980368f7a9dbe8ff4c877babea3608a6d");
 C("job655 exact terminal",x.job.id===161368383526&&x.job.status==="completed"&&x.job.conclusion==="failure");
 C("five completed six attempted23 unattempted",r.completed_targets.length===5&&r.builder_call_attempts===6&&p.targets.length===29&&eq(r.builder_targets,p.targets.slice(0,6).map(t=>t.module)));
 C("strict stopped prefix",r.schema==="p196-native655-ordered-target-original/v1"&&r.status==="FAILED_OR_INCOMPLETE_BATCH_PREFIX_EVIDENCE_RETAINED");
 C("current700 exact",x.core.accepted_count===700&&x.core.pairs.length===700&&r.accepted_catalog_unchanged===700&&r.core_sha256===H.id(x.coreText).sha256&&H.id(x.coreText).git_blob==="ce177bf4b86a95dcb4529a6731aabbd6e64d5f87");
 C("selected367 exact",r.selected_accepted_pairs===367&&r.provider_union_pairs===367&&x.acceptedClosure.pairs.length===367&&r.closure_sha256===H.id(x.acceptedClosureText).sha256);
 C("all367 current source object imports ordinal tuples",x.acceptedClosure.pairs.every(v=>{const c=savedCore.get(v.module);return c&&c.ordinal===v.ordinal&&c.source_sha256===v.source_sha256&&c.object_sha256===v.object_sha256&&eq(c.imports,v.imports);}));
 C("reviewed final plan exact",r.plan_sha256===H.id(x.planText).sha256&&H.id(x.planText).git_blob==="a289236469f3030869e76aaf5c5fddc3cb6fa7c1");
 C("exact selected provider catalog",r.provider_catalog_sha256===p.provider_catalog.sha256&&p.provider_catalog.sha256==="2c8cecbf6552b0166c57fc00e57476f36aac4eb10c756e4eb84dd287f40e0842");
 C("provider and runtime inputs unchanged",r.all367_provider_pairs_runtime_zip_and_receipts_unchanged===true);
 C("all new sources tools verified prefix unchanged",r.all367_and29_sources_tools_and_verified_prefix_unchanged===true);
 C("manual strict intake required",r.automatic_catalog_append===false&&r.root_intake_pending===true);
 C("pinned tools unchanged",eq(r.tools_before,r.tools_after)&&r.tools_before.lean.sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&r.tools_before.checker.sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
 const acceptedSet=new Set(x.acceptedClosure.pairs.map(v=>v.module)),newPairs=[];
 for(let i=0;i<all.length;i++){
  const f=all[i],t=p.targets[i],b=f.original_builder_result,s=x.sources[t.module],sid=H.id(s),tag="target"+(i+1)+": ";
  C(tag+"exact reviewed source identity",f.position===i+1&&f.module===t.module&&b.module===t.module&&sid.bytes===t.source_bytes&&sid.sha256===t.source_sha256&&sid.git_blob===t.source_git_blob&&f.source_sha256===sid.sha256&&b.source_sha256===sid.sha256);
  C(tag+"not already accepted",!savedCore.has(t.module));
  C(tag+"exact direct imports",eq([...s.matchAll(/^import\s+([^\s]+)\s*$/gm)].map(m=>m[1]),t.direct_imports));
  C(tag+"accepted or earlier successful project imports only",t.direct_imports.filter(m=>m.startsWith("P196.")).every(m=>acceptedSet.has(m)||newPairs.some(z=>z.module===m)));
  C(tag+"complete theorem body count",[...s.matchAll(/^(?:private\s+)?theorem\s+/gm)].length===t.theorem_body_count);
  C(tag+"no placeholder proof or axiom declaration",!/\b(?:sorry|admit)\b|^\s*(?:private\s+)?axiom\s/m.test(s));
  C(tag+"source unchanged",b.source_unchanged===true);
  C(tag+"exact655 job metadata",f.new_job.GITHUB_RUN_ID==="52184156045"&&f.new_job.GITHUB_RUN_ATTEMPT==="1"&&f.new_job.GITHUB_SHA===x.run.head_sha&&f.new_job.GITHUB_REF_NAME==="ci/ffba-middle-fifteen-native655-20261223");
  C(tag+"exact source path",b.source==="/home/runner/work/_temp/p196_native655_middle_fifteen/lean/"+t.module.replace(/\./g,"/")+".lean");
  C(tag+"exact tools bound in receipt",b.lean_sha256===r.tools_before.lean.sha256&&b.checker_sha256===r.tools_before.checker.sha256);
  C(tag+"exact original receipt bytes",H.id(x.receipts[i]).sha256===f.original_builder_receipt.sha256);
  C(tag+"planned audit list unchanged",eq(f.expected_audits,t.expected_audits));
  C(tag+"source audit terminal names exact",eq([...s.matchAll(/^#print axioms\s+([^\s]+)\s*$/gm)].map(m=>m[1].split(".").pop()),t.expected_audits.map(m=>m.split(".").pop())));
  C(tag+"same entire earlier successful object prefix",eq(f.new_predecessor_objects,r.completed_targets.slice(0,i).map(z=>({module:z.module,object_bytes:z.object_bytes,object_path:z.object_path,object_sha256:z.object_sha256}))));
  C(tag+"no retry",f.automatic_retry===false);
  C(tag+"exact compiler command",eq(b.steps[0].command,[r.tools_before.lean.path,"-j1","-o",b.source.replace(/\.lean$/,".olean"),b.source]));
  if(i<5){
   C(tag+"compiler and official replay succeeded",b.passed===true&&b.steps.length===2&&b.steps[0].name==="compile"&&b.steps[0].exit_code===0&&b.steps[1].name==="official_kernel_replay"&&b.steps[1].exit_code===0);
   C(tag+"exact official replay module",eq(b.steps[1].command,[r.tools_before.checker.path,t.module]));
   C(tag+"same object after official replay",f.status==="PASS_NEW_TARGET_ORIGINAL_ROOT_INTAKE_PENDING"&&f.accepted_inputs_sources_tools_predecessors_unchanged===true&&/^[0-9a-f]{64}$/.test(f.object_sha256)&&b.olean_sha256===f.object_sha256&&f.object_bytes>0&&f.object_path===b.source.replace(/\.lean$/,".olean"));
   C(tag+"complete clean exact public audits",b.axiom_audit_passed===true&&eq(b.axioms,f.axioms)&&eq(Object.keys(b.axioms).sort(),t.expected_audits.slice().sort())&&Object.values(b.axioms).every(a=>a.every(n=>["propext","Quot.sound","Classical.choice"].includes(n))));
   newPairs.push({module:t.module,source_sha256:sid.sha256,object_sha256:f.object_sha256,imports:t.direct_imports});
  }else{
   C(tag+"failed compile admitted nothing",b.passed===false&&b.steps.length===1&&b.steps[0].name==="compile"&&b.steps[0].exit_code===1&&!b.olean_sha256&&!f.object_sha256);
   C(tag+"specific saved source errors",x.log.includes("EarlierPreimages.lean:219:4: error: type mismatch")&&x.log.includes("EarlierPreimages.lean:379:6: error: unknown identifier 'ElevenOneSixteenTrace'")&&x.log.includes("EarlierPreimages.lean:475:6: error: unknown identifier 'ElevenOneSixteenTrace'"));
  }
 }
 const pre=x.rows.find(y=>y.x.schema==="p196-native655-static-resource-preflight/v1").x,copy=x.rows.find(y=>y.x.schema==="p196-original652-selected367-byte-copy-receipt/v1").x,rt=x.rows.find(y=>y.x.schema==="p196-native655-runtime-restoration/v1").x;
 C("static preflight passed",pre.status==="PASS_STATIC_INPUTS_AST_AND_REAL_RESOURCES"&&pre.compiler_calls===0&&pre.checker_calls===0);
 C("exact byte provider passed",copy.status==="PASS_BYTE_COPY_ORIGINAL652_SELECTED367_AND_RUNTIME_ONLY"&&copy.copied_pairs===367&&copy.opened_archive_member_bodies===735&&copy.selected_pair_bytes===304191108);
 for(const k of ["compiler_calls","checker_calls","installer_calls","runtime_builds","old_intake_calls","acceptance_assessments","accepted_replays","original_log_reads"])C("provider zero "+k,copy[k]===0);
 C("runtime restoration passed without compilation",rt.status==="PASS_EXISTING_RUNTIME_RESTORED_WITHOUT_TOOL_EXECUTION"&&rt.download_attempts===0&&rt.compiler_calls===0&&rt.checker_calls===0&&rt.accepted_rebuilds===0&&rt.accepted_replays===0);
 C("artifact exact original identity",x.artifact.id===18006290342&&x.artifact.size_in_bytes===1346209992&&x.artifact.digest==="sha256:b4f6802ae832f6dd1437d472901f800286dcf0004eee335267f08574ff3e7e0f"&&x.artifact.workflow_run.id===52184156045&&x.artifact.workflow_run.head_sha===x.run.head_sha);
 C("artifact upload observed in original",x.log.includes("Artifact ID 18006290342")&&x.log.includes("SHA256 digest of uploaded artifact zip is b4f6802ae832f6dd1437d472901f800286dcf0004eee335267f08574ff3e7e0f"));
 const failed=checks.filter(c=>!c.pass);
 return {schema:"p196-root-native655-strict-success-prefix-intake/v1",status:failed.length?"REJECT_INTAKE_CHECK_FAILURE":"PASS_FIVE_ADMITTED_SIXTH_FAILURE_RETAINED",checks_count:checks.length,passed:checks.length-failed.length,failed,checks,accepted_before:700,accepted_after:failed.length?700:705,admitted:failed.length?[]:newPairs.map((v,i)=>({...v,ordinal:701+i,source:H.id(x.sources[v.module]),object_bytes:r.completed_targets[i].object_bytes,original_receipt:H.id(x.receipts[i]),original_position:i+1,public_audits:p.targets[i].expected_audits,theorem_bodies:p.targets[i].theorem_body_count})),first_failure:{position:6,module:r.active_target.module,source:H.id(x.sources[r.active_target.module]),receipt:H.id(x.receipts[5]),reason:"Local equality proof and two missing namespace qualifications; compiler exit1, no official replay or accepted object. Failed audit output containing sorryAx is excluded."},unattempted:p.targets.slice(6).map(t=>t.module),original:{run:52184156045,job:161368383526,attempt:1,closed:true,calls:1,raw:x.originalClosure.full_raw_tool_response,log:x.originalClosure.exact_decoded_log,closure:H.id(x.originalClosureText),artifact:x.artifact},console_projection:H.id(x.projectionText),declared_artifact_result_sha256:r.original_result_sha256,console_projection_is_not_artifact_result:true,P196:"UNRESOLVED",unrestricted_First228:"UNRESOLVED",original196_entry:"UNRESOLVED"};
})
