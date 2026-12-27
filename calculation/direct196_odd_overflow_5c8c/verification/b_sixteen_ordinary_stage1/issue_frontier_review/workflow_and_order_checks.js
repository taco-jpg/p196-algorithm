function inspectOrdinary16Controls(t,b,wi,wt,actual,H) {
 const checks=[],derived={workflows:[]};const add=(id,ok,detail)=>checks.push({id,passed:!!ok,detail});
 const same=(a,c)=>JSON.stringify(a)===JSON.stringify(c);
 const p=JSON.parse(b[t.DIR+"/policy.json"]),pr=JSON.parse(b[t.DIR+"/prerequisites.json"]);
 const actualMap=Object.fromEntries(actual.files.map(x=>[x.filename,x]));
 const oldMap=Object.fromEntries(wt.tree.map(x=>[".github/workflows/"+x.path,x.sha]));
 let matches=[];
 for(const row of wi.rows){
  const s=row.body,ls=s.split("\n");const starts=ls.map((x,i)=>/^on:\s*$/.test(x)?i:-1).filter(i=>i>=0);
  let event="",branches=[],hasPush=false;
  if(starts.length===1){const start=starts[0];let end=start+1;while(end<ls.length&&(!/^[^\s#]/.test(ls[end])||!ls[end].trim()))end++;event=ls.slice(start,end).join("\n");hasPush=/^  push:\s*$/m.test(event);
   if(hasPush){const el=event.split("\n"),pi=el.findIndex(x=>/^  push:\s*$/.test(x));let pe=pi+1;while(pe<el.length&&!/^  \S/.test(el[pe]))pe++;const push=el.slice(pi,pe);
    let bi=push.findIndex(x=>/^    branches:/.test(x));if(bi>=0){const x=push[bi].replace(/^    branches:\s*/,"");if(x.startsWith("[")){branches=x.slice(1,x.indexOf("]")).split(",").map(v=>v.trim().replace(/^["']|["']$/g,"")).filter(Boolean);}else{for(let z=bi+1;z<push.length&&/^      - /.test(push[z]);z++)branches.push(push[z].slice(8).trim().replace(/^["']|["']$/g,""));}}
   }
  }
  const simple=!hasPush||(branches.length>0&&branches.every(v=>/^[A-Za-z0-9_/.-]+$/.test(v)));
  const hit=hasPush&&branches.includes(t.branch);if(hit)matches.push(row.path);
  const hashOK=H.git(s)===row.after.git_blob&&H.sha256(s)===row.after.sha256&&H.bytes(s)===row.after.bytes;
  const beforeOK=row.before?oldMap[row.path]===row.before.git_blob:!(row.path in oldMap);
  const actualOK=actualMap[row.path]?actualMap[row.path].sha===row.after.git_blob:row.before?.git_blob===row.after.git_blob;
  add("workflow_whole_and_actual_binding:"+row.path,hashOK&&beforeOK&&actualOK,{before:row.before?.git_blob||null,after:row.after.git_blob,changed:row.changed});
  add("workflow_push_selection:"+row.path,starts.length===1&&simple&&same(branches,row.literal_branch_filters)&&hasPush===row.has_push&&hit===row.matches_reserved_branch,{has_push:hasPush,branches,matches_reserved_branch:hit});
  derived.workflows.push({path:row.path,git_blob:row.after.git_blob,event_block:event.trimEnd(),branches,matches_reserved_branch:hit});
 }
 add("41_workflows_one_native_match",wi.rows.length===41&&Object.keys(oldMap).length===40&&same(matches,[t.workflow]),{workflows:wi.rows.length,matching:matches});
 add("only_two_actual_workflow_changes",same(actual.files.filter(x=>x.filename.startsWith(".github/workflows/")).map(x=>x.filename).sort(),[t.workflow,".github/workflows/research-direct196-a-post36-stage1-outputs.yml"].sort()),{paths:actual.files.filter(x=>x.filename.startsWith(".github/workflows/")).map(x=>x.filename)});
 const native=b[t.workflow],manual=b[".github/workflows/research-direct196-a-post36-stage1-outputs.yml"];
 add("complete_C_manual_workflow_restored",H.sha256(manual)==="c21d6c9ccb4e811ac0d752d2914e445d7efcb03ef5101db3a789badb20d2de4a"&&/^  workflow_dispatch:\s*$/m.test(manual)&&!/^  push:/m.test(manual),{sha256:H.sha256(manual),mode:"manual only"});
 for(const [label,s,group] of [["native",native,"direct196-a-post17-isolated1-5c8c105226cc"],["manual",manual,"direct196-a-post36-stage1-outputs-5c8c105226cc"]]){
  const g=[...s.matchAll(/^  group:\s*(.*)$/gm)].map(x=>x[1]);add("sole_workflow_group:"+label,same(g,[group])&&/^  cancel-in-progress: false$/m.test(s)&&![...s.matchAll(/^    (?:concurrency|uses):/gm)].length,{group,cancel_in_progress:false});
  add("read_only_permissions:"+label,s.includes("permissions:\n  contents: read\n  actions: read")&&!/^\s+(?:contents|actions): write$/m.test(s),{contents:"read",actions:"read"});
 }
 add("native_one_job_fixed40min",/^  verify:\s*$/m.test(native)&&/^    timeout-minutes: 40$/m.test(native)&&!/^  [A-Za-z_][\w-]*:\n    runs-on:/m.test(native.replace(/^  verify:\n/m,"")), {job:"verify",timeout_minutes:40});
 add("native_policy_hash_both_environment_fields",native.includes("      PINS_SHA256: "+H.sha256(b[t.DIR+"/policy.json"]))&&native.includes("          CURRENT_PINS_SHA256: "+H.sha256(b[t.DIR+"/policy.json"])),{sha256:H.sha256(b[t.DIR+"/policy.json"])});
 add("native_prerequisites_before_all_acquisition",native.indexOf('python3 -B "$CONTROL/test_original_three.py"')<native.indexOf('python3 -B "$CONTROL/prepare_original314.py"')&&native.indexOf('python3 -B "$CONTROL/test_original_three.py"')<native.indexOf('python3 -B "$CONTROL/prepare.py"'),{commands:26});
 const fixtureLines=native.split("\n").filter(l=>/python3 -B .*test_[A-Za-z0-9_]+\.py/.test(l));
 add("native26_exact_fixture_commands",fixtureLines.length===26&&pr.retained_commands.every(x=>fixtureLines.some(l=>l.endsWith("python3 -B "+x.path)))&&["test_b_sixteen_ordinary.py","test_historical_contracts.py","test_original_three.py"].every(n=>fixtureLines.filter(l=>l.trim()==='python3 -B "$CONTROL/'+n+'"').length===1),{count:fixtureLines.length});
 add("native_runtime_flags_and_rules_only",native.includes("ulimit -v 8388608")&&native.includes("ulimit -t 1200")&&native.includes("tools/verify.py --rules-only")&&native.includes('LEAN_NUM_THREADS: "1"')&&native.includes("persist-credentials: false"),{memory_kib:8388608,seconds:1200,threads:1});
 const common=b[t.DIR+"/common.py"],entry=b[t.DIR+"/prepare_original314.py"],prep=b[t.DIR+"/prepare.py"],run=b[t.DIR+"/run.py"],acc=b[t.DIR+"/accept.py"],restore=b[t.DIR+"/restore_three.py"];
 const fn=(s,n)=>{const st=s.indexOf("def "+n+"(");if(st<0)return "";let e=s.indexOf("\ndef ",st+4);if(e<0)e=s.length;return s.slice(st,e);};
 const order=(s,a,c)=>s.includes(a)&&s.includes(c)&&s.indexOf(a)<s.indexOf(c);
 add("common_literal_branch_attempt_head_policy_guard",common.includes('"'+t.branch+'"')&&common.includes('os.environ["GITHUB_RUN_ATTEMPT"] == "1"')&&common.includes('digest(policy_path) == os.environ["PINS_SHA256"]')&&common.includes('subprocess.check_output(["git","rev-parse","HEAD"]'),{branch:t.branch});
 add("original314_independent_current_guard",entry.includes('"'+t.branch+'"')&&order(fn(entry,"prepare"),'sha(current_raw) == os.environ["CURRENT_PINS_SHA256"]',"inspect_inputs(")&&fn(entry,"prepare").includes('digest(Path(__file__)) =='),{branch:t.branch});
 add("original314_current_guard_preserves_old_policy",entry.includes('policy["branch"] == "research/direct196-a-suffix-outputs5-5c8c105226cc"')&&entry.includes('"9bf38d3cc4716f396a186012be8bc1677309253b4d067b983ed3fdcfa19a7f6c"'),{old_policy_unchanged:true});
 add("restore_admission_and_stale_caches_before_requests",order(fn(restore,"restore"),"common.verify(","fetch_current_metadata(")&&order(fn(restore,"restore"),"cache_names =","fetch_current_metadata(")&&fn(restore,"restore").includes('cache_names = (CACHE,two.CACHE,one.CACHE,eight.CACHE)'),{caches:["original_three","original_two","original_one","original_eight"]});
 add("one_outer_zip_three_nested_seed_calls",(restore.match(/"\/zip"/g)||[]).length===1&&(fn(restore,"restore").match(/seed_nested\(/g)||[]).length===3&&fn(restore,"restore").includes('<= 2*1048576'),{outer_get_sites:1,nested_seed_calls:3,outer_cap:2097152});
 add("nested_source_pin_before_api_before_copy",order(fn(restore,"seed_nested"),"common.digest(source)","fetch_current_metadata(")&&order(fn(restore,"seed_nested"),"fetch_current_metadata(","common.copy_exact("),{acquire_nested_zip:false});
 add("restore_all_contracts_before_current_receipt",order(fn(restore,"restore"),"validate_all(","common.atomic(")&&["eight.validate_all(","one.validate_all(","two.validate_all(","validate_y_contract("].every(x=>fn(restore,"validate_all").includes(x)),{historical_contracts:"all retained nested plus whole Y"});
 add("prepare_whole_original334_before_payload_copy",order(fn(prep,"prepare"),"common.verify(","common.original_inputs(")&&order(fn(prep,"prepare"),"restorer.restore(",'payload = out/"payload"')&&order(fn(prep,"prepare"),"bindings == original334",'payload = out/"payload"')&&order(fn(prep,"prepare"),'payload = out/"payload"',"common.copy_exact("),{inputs:334});
 add("runner_revalidates_before_first_inventory",order(run,"restorer.validate_restored(","fixed_files =")&&order(run,"ready = dict(accepted)","        check_inputs({})")&&run.includes("accepted == original334"),{ready:334});
 add("runner_fresh_target_only_local_zero",run.includes('config = {"modules":ready,"targets":{name:b},"target_order":[name]}')&&order(run,"for index,name in enumerate(order):","node.mkdir(")&&run.includes("completed = {}"),{global_index:0,local_index:0,new_targets:1});
 add("runner_full_type_audit_before_global_acceptance",order(run,'action = execute("explicit-full-type-and-axiom-audit"','record["completed_targets"].append(name)')&&run.includes('axioms == local["targets"][name]["axioms"]')&&run.includes('digest(audit) == b["audit_sha256"]'),{actions:4,full_type_endpoints:5});
 add("runner_failure_no_global_acceptance",run.includes('record.update(status="FAILED_INCOMPLETE"')&&run.includes('finally:\n        atomic(receipt,record)'),{failure_receipt_preserved:true});
 add("accept_exact_four_commands_and_same_object",acc.includes('names=["strict-build-0","official-same-object-replay-0","audit-imported-endpoints-0",')&&acc.includes('"explicit-full-type-and-axiom-audit"')&&acc.includes('"strict_object_and_replayed_object_identical":True')&&acc.includes('need(actions_seen==4'),{fresh_actions:4});
 add("accept_three_axiom_outputs_match",acc.includes('for audit_name in ("strict-build-0","audit-imported-endpoints-0","explicit-full-type-and-axiom-audit"):')&&acc.includes('target["axioms"]'),{audit_outputs:3});
 add("accept_exact335_objects_no_extra",acc.includes('actual_objects==expected_objects and len(actual_objects)==335')&&acc.includes('target["completed_predecessors"]==[] and target["predecessor_objects"]=={}'),{original_objects:334,fresh_objects:1});
 add("current_accounting_full5_zero_reuse_credit",run.includes('record["fresh_mathematical_endpoint_count"] = 5')&&run.includes('record["endpoint_count"] = 5')&&acc.includes('"fresh_mathematical_endpoints":5')&&acc.includes('"new_mathematical_endpoints":5')&&acc.includes('"new_definition_support_modules":0'),{mathematical_endpoints:5,definition_credit:0});
 add("no_canonical_gate_claim",run.includes('"canonical_full_gate_pass":False')&&run.includes('"accepted_dependency_compilation":False')&&run.includes('"accepted_dependency_replay":False')&&acc.includes('not (root/"lean/.lake/kernel-replay-ok.json").exists()'),{canonical_full_gate:false,accepted_compilation:false,accepted_replay:false});
 add("current_fixture_admission_no_environment_branch_rewrite",!b[t.DIR+"/test_historical_contracts.py"].includes('os.environ["GITHUB_REF_NAME"] =')&&!b[t.DIR+"/test_original_three.py"].includes('os.environ["GITHUB_REF_NAME"] =')&&!restore.includes('historical_common.verify('),{historical_scope_only:true});
 derived.matches=matches;
 return {checks,derived};
}
