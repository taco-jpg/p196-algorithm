function checkFive95Runtime(I,O,H){
 const checks=[],add=(name,ok,detail=null)=>{checks.push({name,passed:!!ok,...(detail===null?{}:{detail})});};
 const J=JSON.parse,eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const c=O.files["prepare_five_union95_gate.py"],r=O.files["git_origin_cache.py"],w=O.files["research-serotine95-five-source-union95.yml.txt"];
 const target=J(O.files["TARGETS.json"]).targets,scope=J(O.files["scope.json"]),project=J(O.files["PROJECT_CLOSURE.json"]);
 const accepted="P196.Actual196NongrowthAdjacency.TenSeventeenFourIncomingProfile";
 function blocks(t){const m=[...t.matchAll(/^(?:def (\w+)\(|class (\w+):)/gm)];return Object.fromEntries(m.map((x,i)=>[x[1]||x[2],t.slice(x.index,i+1<m.length?m[i+1].index:t.length)]));}
 const old=blocks(I.baseline_controller),now=blocks(c);
 add("fixed_generated_scope",eq(O.scope,{new_module_count:5,new_endpoint_count:5,new_native_stages:15,old_module_count:95,source_object_files:190,project_node_count:100}));
 add("all_five_targets_literal",eq(target,J(I.files["TARGETS.json"]).targets)&&eq(scope.targets,target));
 add("accepted174_not_a_new_target",target.every(t=>t.module!==accepted));
 add("five_endpoints_and_full_audits",target.length===5&&target.every(t=>t.endpoints.length===1&&t.explicit_imported_types===1));
 add("prepared_identity_fields_remain_null",["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 add("no_old_build_replay",scope.old_builds===0&&scope.old_replays===0&&scope.new_tool_builds===0);
 add("new1_readiness_truthful",scope.extra1_restoration_binding_pending===!I.received_ready);
 add("recovery_constant_truthful",c.includes("RECOVERY_INPUTS_READY="+(I.received_ready?"True":"False")));
 add("fixed_branch",c.includes('BRANCH="research/serotine95-affine-nine-consumers-r1-native-20261224"'));
 add("current_source_and_workflow_routes",c.includes("SOURCE_PACKET="+JSON.stringify(I.prefix))&&c.includes('WORKFLOW=".github/workflows/research-serotine95-five-source-union95.yml"'));
 add("five_changed_blocks_only",eq(O.function_bindings.filter(x=>x.changed).map(x=>x.name),["load_scope","bind_control_review","preflight","prepare","NativeGate"]));
 for(const [name,b]of Object.entries(old))if(!["load_scope","bind_control_review","preflight","prepare","NativeGate"].includes(name))
   add("literal_block:"+name,now[name]===b);
 for(const b of O.method_bindings)add("native_method_partition:"+b.name,b.changed===["__init__","execute"].includes(b.name));
 add("class_stage_command_body_literal",O.method_bindings.find(x=>x.name==="stage").literal_unchanged);
 add("current29_role_names",Object.keys(O.roles).length===29&&["previous_provider_union","received_git1_restorer","received_git1_restoration_plan","received_original_validator","received174_original_case"].every(k=>k in O.roles));
 add("control_binds_actual_source_and_two_reviewers",now.bind_control_review.includes('review["reviewed_commit"]==scope["source_commit"]')&&now.preflight.includes("len(reviewers)==len(set(reviewers))==2"));
 add("new_control_flags_required",["base94_restoration_preserved","received_git1_ready","literal_received_validator_preserved","accepted174_excluded_from_new_targets"].every(k=>now.bind_control_review.includes('review["'+k+'"] is True')));
 add("fixed_strict_flags",c.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]'));
 add("fixed_memory_and_time",c.includes("CAP=8*1024**3\nBUDGET=1200\n"));
 add("workflow_checkout_shallow",w.includes("fetch-depth: 2"));
 add("workflow_read_permissions",w.includes("permissions:\n  contents: read\n  actions: read\n"));
 add("workflow_single_cpu_and_limits",w.includes("ulimit -v 8388608")&&w.includes("ulimit -s 65536")&&w.includes("ulimit -t 1200")&&w.includes('taskset -c "$R95_CPU" timeout --signal=TERM --kill-after=10s 1200'));
 add("workflow_no_dispatch",!w.includes("workflow_dispatch")&&w.includes("cancel-in-progress: false"));
 add("workflow_new_installer_syntax_gate",w.includes(I.prefix+"/restore_received_git1.py "+I.prefix+"/validate_received_originals.py\n"));
 add("reader_body_literal",r.slice(r.indexOf("\ndef "))===I.baseline_reader.slice(I.baseline_reader.indexOf("\ndef ")));
 add("reader_derived_prefix_guard",r.includes('CACHE_PREFIX.rsplit("/", 1)[0] + "/"'));
 const m=J(O.files["GIT_ORIGIN_CACHE_MANIFEST.json"]);
 add("cache_counts_computed",eq(O.cache_counts,[m.entries.length,Object.keys(m.original_api_commits).length,m.entries.filter(x=>x.content_kind==="opaque_binary").length]));
 add("all_cache_routes_current",m.entries.every(e=>e.cache_path===I.prefix+"/origin-cache/"+e.original_commit+"/"+e.original_path));
 add("binding_exact_reader_status",J(O.files["ORIGIN_CACHE_BINDING.json"]).status==="ACTUAL_DATA_SNAPSHOT_BOUND_RUNTIME_PENDING");
 add("cache_runtime_original_requests_zero",c.includes('review["historical_git_fetches"]==0')&&r.includes("original_endpoint_requests"));
 for(const file of ["PROVIDER_UNION94.json","restore_received_git3.py","EXTRA_PROVIDER_RESTORATION_PLAN.json","PROVIDER_UNION.json","restore_union91.py","restore_original_members.py","original_provider.py","RECEIVED_1912.json","RECEIVER_EXPECTED_PLAN.json","NATIVE_1912_EXPECTED.json","CARRIER85_MANIFEST.json","CARRIER85_INVENTORY.json","CARRIER85_NATIVE_ACCEPTANCES.json","validate_received_originals.py","RECEIVED174_ORIGINAL_CASE.json"])
   add("literal_input:"+file,O.files[file]===I.files[file]);
 const u94=J(O.files["PROVIDER_UNION94.json"]),u95=J(O.files["PROVIDER_UNION95.json"]);
 add("all94_provider_rows_literal",eq(u95.providers.slice(0,94),u94.providers)&&eq(u95.order.slice(0,94),u94.order));
 add("exact95_provider_order",u95.order.length===95&&new Set(u95.order).size===95&&u95.order[94]===accepted);
 add("same100_DAG",project.project_order.length===100&&eq(project.project_order,u95.order.concat(target.map(t=>t.module))));
 const seen=new Set();for(const name of project.project_order){add("topological:"+name,project.project_edges[name].every(d=>seen.has(d)));seen.add(name);}
 add("prepare94_before_git1_before_runtime",now.prepare.indexOf("assert len(old)==94")<now.prepare.indexOf("restore_received_git1.restore(")&&now.prepare.indexOf("restore_received_git1.restore(")<now.prepare.indexOf("provider=provider_module()"));
 add("restore_five_argument_protocol",now.prepare.includes("restore_received_git1.restore(HERE,CONTEXT,EVIDENCE,origin_cache(),restoration94)"));
 add("base94_result_shape",now.prepare.includes('"status":"VERIFIED","provider_count":94,"source_object_files":188')&&now.prepare.includes('"providers":{m:{"source":{"bytes":old[m]["source_bytes"]'));
 add("base94_map_unchanged_after_append",now.prepare.includes('canonical_json({m:old[m] for m in EXPECTED_PREVIOUS_MODULES})==previous_old'));
 add("exact_returned1_and_complete95",now.prepare.includes('received_result["extra_provider_count"]==1')&&now.prepare.includes('received_result["source_object_files"]==2')&&now.prepare.includes("len(old)==95 and set(old)==set(EXPECTED_OLD_MODULES)"));
 add("native_requires_git1_evidence",now.NativeGate.includes('received_path=EVIDENCE/"EXTRA_RECEIVED_GIT1_RESULT.json"')&&now.NativeGate.includes("for result in (restored_result,extra_result,received_result):"));
 add("native95_entry_counts",now.NativeGate.includes('self.bound["provider_union_count"]==95')&&now.NativeGate.includes('self.bound["source_object_files"]==190'));
 add("native15_stage_result",now.NativeGate.includes("len(self.receipts)==15 and len(self.accepted)==5")&&now.NativeGate.includes('"native_processes":15'));
 add("native_no_new174_object",now.NativeGate.includes('assert all(not (CONTEXT/module_path(m,".olean")).exists() for m in EXPECTED_MODULES)'));
 add("object_cap_exact4MiB",O.files["restore_received_git1.py"].includes("MAX_OBJECT_BYTES = 4194304"));
 add("whole_old94_context_validation",O.files["restore_received_git1.py"].includes('set(original_context["dependencies"]) == set(by)'));
 add("descriptor_full_record_type_binding",O.files["restore_received_git1.py"].includes('descriptor["accepted_records"] == [row["accepted_record"]')&&O.files["restore_received_git1.py"].includes('descriptor["full_public_types"] =='));
 add("actual10_members_required",O.files["restore_received_git1.py"].includes('set(origins) == expected_keys and len(origins) == 10'));
 add("every_new_pair_checked",now.prepare.includes('check(CONTEXT/module_path(module,suffix),entry[role]["sha256"],entry[role]["bytes"])'));
 add("plan_only_declared_pending_or_ready",J(O.files["EXTRA_RECEIVED_GIT1_PLAN.json"]).status===(I.received_ready?"VERIFIED_RECEIVED_MEMBERS":"PENDING_ACTUAL_VERIFIED_RECEIVED174"));
 for(const t of target){
   for(const role of ["source","audit"]){const path=t[role+"_path"].slice(I.prefix.length+1);add("target_pin:"+t.module+"/"+role,H(O.files[path]).sha256===t[role+"_sha256"]&&H(O.files[path]).bytes===t[role+"_bytes"]);}
   const rp=t.original_source_review;
   add("genuine_authority:"+t.module,H(O.files[rp.local_file]).git_blob===rp.git_blob&&H(O.files[rp.local_file]).sha256===rp.sha256);
   for(const [commit,path]of [[t.source_origin_commit,t.source_origin_path],[t.audit_origin_commit,t.audit_origin_path],[rp.commit,rp.path]])
     add("cache_target_address:"+t.module+"/"+path,m.entries.some(e=>e.original_commit===commit&&e.original_path===path));
 }
 const prefix=I.prefix+"/",cases=[
  [prefix+"GIT_ORIGIN_CACHE_MANIFEST.json",true],
  [prefix+"metadata/current.json",true],
  ["research/checkpoints/actual196-six-source-union94-native-preparation/GIT_ORIGIN_CACHE_MANIFEST.json",false],
  ["research/checkpoints/actual196-eight-exterior-native-preparation/GIT_ORIGIN_CACHE_MANIFEST.json",false],
  [I.prefix+"-sibling/GIT_ORIGIN_CACHE_MANIFEST.json",false],
  [I.prefix+"x/GIT_ORIGIN_CACHE_MANIFEST.json",false],
  [I.prefix,false],
  ["research/checkpoints/GIT_ORIGIN_CACHE_MANIFEST.json",false]
 ];
 for(const [path,wanted]of cases)add("derived_prefix_boundary:"+path,path.startsWith(prefix)===wanted);
 const failures=checks.filter(c=>!c.passed);
 return {schema:"p196-five95-runtime-static-checks-v1",status:failures.length?"FAILED":"PASS",checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,failures,
   qualification:"Pure JavaScript structural, full-byte, DAG and prefix-boundary checks. No Python or Lean execution, native proof process, original endpoint, opaque payload or ref operation."};
}
