
function review(I,H){
 const checks=[],add=(id,pass)=>checks.push({id,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),sort=x=>[...x].sort();
 const A=JSON.parse(I.activation),B=JSON.parse(I.baseActivation),C=JSON.parse(I.commit),P=JSON.parse(I.parentCommit),D=JSON.parse(I.compare),F=JSON.parse(I.failureMap),J=JSON.parse(I.failureJobs),R=JSON.parse(I.failureRun),E=JSON.parse(I.delta),packet=A.packet,workflow=".github/workflows/p196-terminal-three.yml";
 const pinIds={workflow:"55f290716128e33aeeb26613d83e5c1fc0222cc1",oldWorkflow:"a453147729cea7cc3e27356375a285218b20720c",activation:"ba93ef4d25e268744712ca6ff12657a69703bdcf",baseActivation:"512370529e20c64f061a9ad41267054f24cc5c1e",failureMap:"ee95910f2eee71fd8d0a6a08c830078fd527d1d3",common:"f11b611f6815f44ae6f966712e0df0a22e49fc83",guard:"2b44087b2b74cee86505cca80771d16870f10a18",maintenance:"d7e40b3aa4db9e64d55578f80163026edb559334",runner:"433d4487a7f01f0b3c1898aab8cd1db504a73413",frozenLoader:"dd7d93e99a89e9522ce4066ff4083ef64492d133",failureLog:"118bcd1301249510d025622c7b96ea8de76fec03",failureJobs:"73b34d53a0f1c635952fd3a49a99cd29b82e2479",failureRun:"eefe2f20eb4ef284c783dc40f112b55b3a6a55fd",authorMap:"ecf99c30e056f1e7c5f2da96f3dfc54299f9eed9",delta:"f32b07871fa4dd93ff1b9b079d171a6ee4afbc7e"};
 for(const[k,id]of Object.entries(pinIds))add("input."+k,H.pin(I[k]).git_blob===id);
 const oldHash="824b587258a05ffff26d991984042f34cb39e46c80b160db7b6ca51eb7bb039b",newHash=H.pin(I.guard).sha256;
 add("old.two_stale_guard_pins",I.oldWorkflow.split(oldHash).length===3);
 add("selected.two_exact_guard_pins",I.workflow.split(newHash).length===3&&!I.workflow.includes(oldHash));
 const forward=I.oldWorkflow.replaceAll(oldHash,newHash).replace("          fetch-depth: 1","          fetch-depth: 8");
 add("whole_forward",forward===I.workflow);
 add("whole_inverse",I.workflow.replaceAll(newHash,oldHash).replace("          fetch-depth: 8","          fetch-depth: 1")===I.oldWorkflow);
 const oldLines=I.oldWorkflow.split("\n"),newLines=I.workflow.split("\n"),changed=[];
 for(let i=0;i<Math.max(oldLines.length,newLines.length);i++)if(oldLines[i]!==newLines[i])changed.push({line:i+1,old:oldLines[i],new:newLines[i]});
 add("exact_three_lines",eq(changed,E.changed_lines)&&eq(changed.map(x=>x.line),[49,65,140]));
 add("same_file_length",H.pin(I.workflow).bytes===7681&&H.pin(I.oldWorkflow).bytes===7681);
 const blocks=[...I.workflow.matchAll(/expected=\{([\s\S]*?)\}/g)],bodies={"native_common.py":I.common,"guard.py":I.guard,"maintenance.py":I.maintenance,"run_native.py":I.runner},cross=[];
 add("all_bootstrap_blocks",blocks.length===2);
 for(let i=0;i<blocks.length;i++){
  const entries=[...blocks[i][1].matchAll(/"([^"]+\.py)":"([0-9a-f]{64})"/g)];
  add("bootstrap.exact_keys."+i,eq(entries.map(x=>x[1]),i?["native_common.py","guard.py","run_native.py"]:["native_common.py","guard.py","maintenance.py"]));
  for(const e of entries){
   const path=packet+"/"+e[1],p=A.reviewed_files[path],actual=H.pin(bodies[e[1]]);
   add("bootstrap.manifest."+i+"."+e[1],p.sha256===e[2]);
   add("bootstrap.full_bytes."+i+"."+e[1],actual.sha256===e[2]&&actual.git_blob===p.git_blob&&actual.bytes===p.bytes&&p.mode==="100644");
   cross.push({job:i?"native":"maintenance",path,expected_sha256:e[2],manifest:p,actual});
  }
 }
 add("all_six_checksum_literals_covered",cross.length===6&&(I.workflow.match(/[0-9a-f]{64}/g)||[]).length===cross.length);
 add("packet_path",I.workflow.includes("  P196_PACKET: "+packet));
 add("both_bootstrap_assertions",(I.workflow.match(/assert hashlib\.sha256\(path\.read_bytes\(\)\)\.hexdigest\(\)==digest,name/g)||[]).length===2);
 const chunks=I.workflow.split("\n  native:\n");
 add("maintenance_depth8_native_depth1",chunks.length===2&&(chunks[0].match(/fetch-depth: 8/g)||[]).length===1&&(chunks[1].match(/fetch-depth: 1/g)||[]).length===1&&(I.workflow.match(/fetch-depth:/g)||[]).length===2);
 add("native_section_only_guard_pin",chunks[1]===I.oldWorkflow.split("\n  native:\n")[1].replaceAll(oldHash,newHash));
 add("ancestor_three_commits_within8",C.parents.length===1&&C.parents[0].sha===P.sha&&P.parents.length===1&&P.parents[0].sha==="cf4728ea95099162c42d3c51013b7abde02d32b2"&&3<=8);
 add("ancestor_guard_preserved",I.frozenLoader.includes('SNAPSHOT = "cf4728ea95099162c42d3c51013b7abde02d32b2"')&&I.frozenLoader.includes('git(root, "merge-base", "--is-ancestor", SNAPSHOT, "HEAD")'));
 add("native_parent_fetch_preserved",I.guard.includes('git(root, "fetch", "--no-tags", "--depth=1", "origin", ref)'));

 add("candidate.commit_tree",C.sha==="12fda871abc08ab412367f98095549841e27d3c1"&&C.tree.sha==="3352f9547b473825e9ddf3775ddcaf36b1da0918");
 add("candidate.manifest_pointer",C.message.includes("Terminal-CI-Manifest: "+pinIds.activation));
 add("candidate.parent_base_event",eq(A.parents,[P.sha])&&A.base_commit===P.sha&&A.event_before===P.sha);
 add("parent.original_tree",P.sha==="9795737bdcf824034d0bcdc964fc3be58e5ae5e6"&&P.tree.sha==="1189246106866682b4345175596dc7932c1516e4"&&P.message.includes("Terminal-CI-Manifest: "+pinIds.baseActivation));
 add("compare.exact_one_path",D.base_commit.sha===P.sha&&D.merge_base_commit.sha===P.sha&&D.ahead_by===1&&D.behind_by===0&&D.total_commits===1&&D.files.length===1&&D.files[0].filename===workflow&&D.files[0].sha===pinIds.workflow&&D.files[0].status==="modified");
 add("manifest.delta",A.delta.length===1&&A.delta[0].path===workflow&&eq(A.delta[0].old,{mode:"100644",git_blob:pinIds.oldWorkflow})&&eq(A.delta[0].new,{mode:"100644",git_blob:pinIds.workflow}));
 let tree=C.tree.sha;for(const [i,name]of [".github","workflows","p196-terminal-three.yml"].entries()){
  const b=JSON.parse(I.treeBodies[tree]),e=b.tree.find(x=>x.path===name);add("tree.complete."+i,b.sha===tree&&!b.truncated&&!!e);
  if(i<2){add("tree.directory."+i,e.type==="tree"&&e.mode==="040000");tree=e.sha;}else add("tree.workflow_leaf",e.mode==="100644"&&e.type==="blob"&&e.sha===pinIds.workflow&&e.size===7681);
 }
 const wp=A.reviewed_files[workflow],wactual=H.pin(I.workflow);
 add("actual_workflow_manifest",wp.mode==="100644"&&["git_blob","sha256","bytes"].every(k=>wp[k]===wactual[k]));
 add("reviewed62.same_set",Object.keys(A.reviewed_files).length===62&&eq(sort(Object.keys(A.reviewed_files)),sort(Object.keys(B.reviewed_files))));
 for(const[k,p]of Object.entries(B.reviewed_files))if(k!==workflow)add("unchanged_execution."+k,eq(A.reviewed_files[k],p));
 add("five_maintenance_literal",Object.keys(A.reviewed_maintenance_files).length===5&&eq(A.reviewed_maintenance_files,B.reviewed_maintenance_files));
 add("ten_policy_literal",Object.keys(A.unchanged_policy_files).length===10&&eq(A.unchanged_policy_files,B.unchanged_policy_files));
 add("generated_outputs_literal",eq(A.reviewed_generated_outputs,B.reviewed_generated_outputs));
 add("archived_workflow_historical",eq(A.reviewed_files[packet+"/workflow.yml.txt"],B.reviewed_files[packet+"/workflow.yml.txt"])&&A.reviewed_files[packet+"/workflow.yml.txt"].git_blob===pinIds.oldWorkflow);
 for(const k of ["schema","repository","ref","packet","workflow","unknown_prior_runs_untouched","preserved_original_attempt"])add("activation.fixed."+k,eq(A[k],B[k]));
 add("review_gate_current",A.mode==="maintenance_only"&&A.independent_control_review.status==="PENDING_NARROW_REVIEW"&&A.independent_control_review.inherited_whole_review.map==="03b352ab4074241dce1a6419cfb7daafec85f644");
 add("failure.original_run",R.id===52758636638&&R.head_sha===P.sha&&R.run_attempt===1&&R.conclusion==="failure");
 add("failure.bootstrap_pin",I.failureLog.includes('"guard.py":"'+oldHash+'"')&&I.failureLog.includes("AssertionError: guard.py")&&I.failureLog.includes("Process completed with exit code 1."));
 add("failure.native_skipped",J.jobs.some(j=>j.id===163294132224&&j.name==="native"&&j.conclusion==="skipped")&&F.native_actions===0);
 add("failure.maintenance_bootstrap_step",J.jobs.some(j=>j.name==="maintenance"&&j.steps.some(s=>s.name==="Bind controller bytes and run all required maintenance"&&s.conclusion==="failure")));
 add("failure.preserved_additively",A.preserved_prior_attempts.some(r=>r.run_id===52758636638));
 add("mandatory_native_dependency",I.workflow.includes("needs.maintenance.result == 'success'")&&I.workflow.includes("needs.maintenance.outputs.native_ready == 'true'"));
 add("permissions_literal",I.workflow.slice(0,I.workflow.indexOf("jobs:"))===I.oldWorkflow.slice(0,I.oldWorkflow.indexOf("jobs:")));
 add("no_action_invoked",I.runtime.python_actions===0&&I.runtime.native_actions===0&&I.runtime.ref_actions===0);
 return {schema:"p196-bootstrap-depth-independent-checks-v1",status:checks.every(c=>c.pass)?"PASS_NARROW_WORKFLOW_SOURCE_REVIEW":"FINDINGS",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,bootstrap_cross_file_rows:cross,changed_lines:changed,qualification:"Pure JavaScript checks and complete source/metadata review. No Python, workflow, native, provider or ref action. Original52758636638 remains a bootstrap failure with native skipped."};
}
return review;
