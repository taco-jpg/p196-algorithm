function validateRoot641(files,provider,memberChecks,workflows,workflowBodies,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&(!b.git_blob||a.git_blob===b.git_blob),json=p=>JSON.parse(files[p]);
 const plan=json("target_plan.json"),core=json("core667.json"),closure=json("accepted333_closure.json"),manifest=json("controls_manifest.json"),inv=json("inherited_workflow_inventory.json");
 const ids=new Map(memberChecks.map(x=>[x.path,x]));
 ck("full260_members_already_authenticated",memberChecks.length===259&&memberChecks.every(x=>x.pass)&&Object.keys(files).length===260);
 ck("fixed26_scope",plan.targets.length===26&&plan.targets.reduce((n,x)=>n+x.theorem_body_count,0)===284&&plan.targets.reduce((n,x)=>n+x.expected_audits.length,0)===171&&plan.targets.reduce((n,x)=>n+x.source_bytes,0)===545395);
 ck("accepted667_exact",core.accepted_count===667&&core.pairs.length===667&&ids.get("core667.json").sha256==="9cdf11268859e344fa99f6e7b89cf9012d6b236307306a8f8a74ee5a3f96f4a9");
 ck("frozen_base",plan.base_authority.commit==="44556d6e47bb19d09c5fc9342bb044609b1ead0c"&&plan.base_authority.tree==="e4aac75f51a0a76e79f105b176f6763295e75ec4");
 ck("exact_known_closure",closure.pairs.length===333&&ids.get("accepted333_closure.json").sha256==="4af000c2df09909e34aeb9075e2e3db984d75ea9c512294aaea2224ee3c684df");
 const accepted=new Map(core.pairs.map(x=>[x.module,x]));
 for(const x of closure.pairs){const a=accepted.get(x.module);ck("accepted_tuple:"+x.module,!!a&&a.source_sha256===x.source_sha256&&a.object_sha256===x.object_sha256&&JSON.stringify(a.imports)===JSON.stringify(x.imports));}
 for(const t of plan.targets){const id=ids.get(t.source_file);ck("pending_source:"+t.module,!accepted.has(t.module)&&id&&id.bytes===t.source_bytes&&id.sha256===t.source_sha256&&id.git_blob===t.source_git_blob);}
 ck("exact_first_repair",plan.targets[0].source_sha256==="d0b314d9a6584f583f5561d453d64758cca4cde55f59061dc91ea6370b4769ac");
 for(const x of manifest.files){const id=ids.get(x.path);ck("runtime_manifest:"+x.path,!!id&&same(id,x));}
 const pb=JSON.parse(provider["AUTHOR_BINDING.json"]),pids={};for(const x of pb.files){const id=H.id(provider[x.path]);pids[x.path]=id;ck("provider_member:"+x.path,same(id,x));}
 ck("complete_provider40",Object.keys(provider).length===40&&pb.files.length===39);
 const inputs=json("provider_inputs/original640.json");for(const x of inputs.files)ck("provider_input:"+x.path,!!pids[x.path]&&same(pids[x.path],x));
 ck("provider_inputs26",inputs.files.length===26);
 ck("provider_source_exact",pids["copy_original640_selected333.py"].sha256===plan.providers[0].script_sha256&&pids["copy640_spec.json"].sha256==="2ce3a2e806edcb998b708a033283b4f9394b7883b614b63cc82ad4cfd04b57d0");
 ck("no_accepted_reexecution",plan.acceptance.recompile_accepted===false&&plan.acceptance.replay_accepted===false&&plan.acceptance.existing_gate_or_intake_rerun===false&&plan.acceptance.accepted_compile_or_checker_targets.length===0);
 const r=plan.resources;ck("native_guards_literal",r.rlimit_as_bytes===8589934592&&r.rlimit_cpu_seconds===1200&&r.subprocess_wall_timeout_seconds===1200&&r.cpu_affinity_slots===1&&r.lean_threads===1&&r.lean_flag==="-j1"&&r.max_heartbeats===4000000&&r.guards_changed===false);
 function pyFunction(s,name){const at=s.indexOf("def "+name+"(");if(at<0)return null;const rest=s.slice(at),next=rest.slice(1).search(/^def /m);return next<0?rest:rest.slice(0,next+1);}
 const vf=pyFunction(files["run_new_targets.py"],"verify_success"),vo=pyFunction(provider["evidence/original_run_new_targets.py.txt"],"verify_success");ck("complete_strict_verifier_literal",typeof vf==="string"&&vf.length>0&&vf===vo);
 ck("base_workflows71",workflows.length===71&&inv.files.length===71);
 for(const w of workflows){const row=inv.files.find(x=>x.path===w.path);ck("frozen_workflow:"+w.path,!!row&&row.git_blob===w.sha&&row.bytes===w.size);}
 const triggerRows=[];for(const [path,s]of Object.entries(workflowBodies)){const pre=s.split(/^jobs:/m)[0],a=pre.match(/^    branches:\s*\[([^\]\n]+)\]/m),b=pre.match(/^    branches:\s*\n((?:      - [^\n]+\n)+)/m);const branches=a?a[1].split(",").map(x=>x.trim().replace(/^['"]|['"]$/g,"")):b?b[1].trim().split("\n").map(x=>x.trim().slice(2).trim().replace(/^['"]|['"]$/g,"")):[];const exact=branches.length>0&&branches.every(x=>!/[*!?\[\]{}]/.test(x));const fires=branches.includes(plan.activation_branch);ck("inherited_push_excluded:"+path,exact&&!fires&&/^  push:/m.test(pre));triggerRows.push({path,branches,exact_branch_filters:exact,new_branch_fires:fires});}
 ck("new_workflow_exact_branch",files["workflow.template.yml.txt"].includes("      - "+plan.activation_branch+"\n")&&files["workflow.template.yml.txt"].includes("github.run_attempt == 1")&&files["workflow.template.yml.txt"].includes("cancel-in-progress: false"));
 return {schema:"p196-native641-root-static-input-and-trigger-gate/v1",status:checks.every(x=>x.pass)?"PASS_PENDING_INDEPENDENT_CONTROL_PEER_AND_ACTUAL_CANDIDATE":"FAIL",checks,triggerRows,provider_identities:pids,prior_author3543_and_peer_counts_not_rerun:true,accepted_proofs_reexecuted:0,original_endpoints_accessed:0};
}