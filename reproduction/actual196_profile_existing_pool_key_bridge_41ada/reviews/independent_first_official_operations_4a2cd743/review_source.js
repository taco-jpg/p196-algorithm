function reviewExistingPoolOfficialSource(F,H) {
  const failures=[],categories={},derivations=[],unchanged=[],selectors=[];
  const check=(category,ok,label)=>{categories[category]=(categories[category]||0)+1;if(!ok)failures.push({category,label});};
  const J=p=>JSON.parse(F[p].raw),raw=p=>F[p].raw,eq=(a,b)=>H.json(a)===H.json(b),hash=s=>H.identity(s).sha256;
  const plan=J("plan.json"),request=J("request"),manifest=J("manifest"),tree=J("tree"),oldTree=J("original_tree");
  const rows=new Map(manifest.files.map(x=>[x.path,x])),entries=new Map(tree.tree.map(x=>[x.path,x]));
  const pin=p=>F[p]?.id||rows.get(p);
  check("tree",tree.truncated===false&&tree.sha===F.owned_tree&&rows.size===3247,"complete current tree");
  check("tree",tree.tree.filter(x=>x.type==="blob").length===3248&&entries.get("source_manifest.json")?.sha===F.manifest.id.git_blob,"manifest and self");
  for(const row of manifest.files){const e=entries.get(row.path);check("tree_identity",e?.type==="blob"&&e.mode==="100644"&&e.sha===row.git_blob&&e.size===row.bytes,row.path);}
  for(const [path,r]of Object.entries(F)){if(!r||typeof r.raw!=="string"||!rows.has(path))continue;const p=rows.get(path),v=H.identity(r.raw);check("raw_identity",v.sha256===p.sha256&&v.bytes===p.bytes&&v.git_blob===p.git_blob,path);}
  const parent=J("history/parent_source_inventory.json"),oldEntries=new Map(oldTree.tree.map(x=>[x.path,x]));
  check("original_tree",oldTree.truncated===false&&parent.files.length===1690&&parent.commit===plan.compile_preparation_commit&&parent.prefix===plan.parent_source_prefix,"prepared original1690");
  for(const row of parent.files){const e=oldEntries.get(row.path);check("original_tree",e?.type==="blob"&&e.mode==="100644"&&e.sha===row.git_blob&&e.size===row.bytes,row.path);}
  const pairSpecs=[
    ["history/stage1_scope_source_parent.py.inc","source_scope.py.inc","derivations/source_scope.py.inc.json"],
    ["history/stage1_wrapper_source_parent.py.template","run_first_replay.py.template","derivations/run_first_replay.py.template.json"],
    ["history/accepted_stage1_freezer.py","freeze_actual_plan.py","derivations/freeze_actual_plan.py.json"],
    ["history/accepted_checkout_restorer.py","restore_inputs.py","derivations/restore_inputs.py.json"],
    ["history/stage1_printer_source_parent.py","print_retained_diagnostics.py","derivations/print_retained_diagnostics.py.json"],
    ["history/stage1_workflow_source_parent.yml","workflow_draft.yml","derivations/workflow_draft.yml.json"],
    ["history/accepted_stage1_coordinator.py","run_first_official.py","derivations/run_first_official.py.json"]
  ];
  const offsets=(s,q)=>{if(typeof q!=="string"||!q.length)throw Error("Empty replacement forbidden");const a=[];let p=0;for(;;){const at=s.indexOf(q,p);if(at<0)return a;a.push(at);p=at+q.length;}};
  const functionBodies=s=>{const out={},lines=s.split("\n");for(let i=0;i<lines.length;i++){const m=/^( *)def ([A-Za-z_][A-Za-z0-9_]*)\(/.exec(lines[i]);if(!m)continue;let e=i+1;for(;e<lines.length;e++)if(lines[e].trim()&&lines[e].match(/^ */)[0].length<=m[1].length)break;out[m[2]]=lines.slice(i,e).join("\n").replace(/\n+$/,"");}return out;};
  for(const [beforePath,afterPath,deltaPath]of pairSpecs){
    const before=raw(beforePath),after=raw(afterPath),d=J(deltaPath);let v=before,n=0;
    check("derivation",hash(before)===d.parent_sha256&&H.identity(before).bytes===d.parent_bytes,afterPath+" parent");
    check("derivation",hash(after)===d.output_sha256&&H.identity(after).bytes===d.output_bytes,afterPath+" output");
    for(const [i,o]of d.operations.entries()){const at=offsets(v,o.from);check("derivation",hash(v)===o.input_sha256&&eq(at,o.positions_in_input)&&at.length===o.count,afterPath+" input"+i);v=v.split(o.from).join(o.to);check("derivation",hash(v)===o.output_sha256,afterPath+" output"+i);for(const at of o.positions_in_output)check("derivation_offset",v.slice(at,at+o.to.length)===o.to,afterPath+" new"+i+"@"+at);n+=o.count;}
    check("derivation",v===after&&d.operation_count===d.operations.length&&d.replacement_count===n,afterPath+" complete forward");
    for(const [i,o]of d.operations.slice().reverse().entries()){for(const at of o.positions_in_output.slice().reverse()){check("inverse",v.slice(at,at+o.to.length)===o.to,afterPath+" segment"+i);v=v.slice(0,at)+o.from+v.slice(at+o.to.length);}check("inverse",hash(v)===o.input_sha256,afterPath+" hash"+i);}
    check("inverse",v===before,afterPath+" exact inverse");
    derivations.push({source:afterPath,operations:d.operations.length,substitutions:n,forward_exact:true,inverse_exact:v===before});
    const a=functionBodies(before),b=functionBodies(after);for(const name of Object.keys(a))if(a[name]===b[name]){check("unchanged_function",hash(a[name])===hash(b[name]),afterPath+":"+name);unchanged.push({parent:beforePath,current:afterPath,name,sha256:hash(a[name]),bytes:H.identity(a[name]).bytes});}
  }
  check("derivation_totals",derivations.reduce((n,x)=>n+x.operations,0)===113&&derivations.reduce((n,x)=>n+x.substitutions,0)===160,"113 operations160 substitutions");
  check("unchanged_count",unchanged.length===40,"40 unchanged functions");
  const named={
    workflow_sha256:"workflow_draft.yml",requirements_sha256:"requirements.json",restorer_sha256:"restore_inputs.py",freezer_sha256:"freeze_actual_plan.py",official_plan_sha256:"expected/plan.json",wrapper_sha256:"expected/run_first_replay.py",helper_sha256:"replay_owned_module.py",template_sha256:"run_first_replay.py.template",source_scope_sha256:"source_scope.py.inc",plan_seed_sha256:"plan_seed.json",frozen_input_inventory_sha256:"frozen_inputs.json",actual_compile_binding_sha256:"actual_compile_acceptance.json",diagnostic_printer_sha256:"print_retained_diagnostics.py",parent_source_inventory_sha256:"history/parent_source_inventory.json",checkout_payload_index_sha256:"checkout_payload_index.json",harness_sha256:"original_hosted_compile_source/compile_source/harness/compile_new_module.py",execution_inputs_sha256:"original_hosted_compile_source/compile_source/harness/execution_inputs.json",inventory_sha256:"original_hosted_compile_source/compile_source/harness/import_inventory.json",endpoint_plan_sha256:"original_hosted_compile_source/compile_source/harness/endpoint_plan.json",compile_receipt_sha256:"original_compile_evidence/compiler_stage_receipt.json",compiled_report_sha256:"original_compile_evidence/compiled_only_report.json",original_compile_custody_manifest_sha256:"original_compile_evidence/decoded_custody.json",independent_actual_strict_review_sha256:"original_compile_evidence/independent_strict_review.json",original_intake_review_sha256:"original_compile_evidence/independent_strict_review.json",runtime_restorer_sha256:"helpers/restore_runtime_portable.py",artifact_downloader_sha256:"helpers/download_bootstrap_artifacts.py"
  };
  for(const [key,path]of Object.entries(named))check("named_plan",plan[key]===pin(path)?.sha256,key);
  const requested=request.expected_current_review_bindings;
  const mapping={hosted_plan_sha256:"plan.json",coordinator_sha256:"run_first_official.py",restorer_sha256:"restore_inputs.py",requirements_sha256:"requirements.json",harness_sha256:named.harness_sha256,execution_inputs_sha256:named.execution_inputs_sha256,workflow_sha256:"workflow_draft.yml",freezer_sha256:"freeze_actual_plan.py",plan_sha256:"expected/plan.json",wrapper_sha256:"expected/run_first_replay.py",helper_sha256:"replay_owned_module.py",compile_receipt_sha256:"original_compile_evidence/compiler_stage_receipt.json"};
  for(const [key,path]of Object.entries(mapping))check("request_pin",requested[key]===pin(path)?.sha256,key);
  const constants=s=>Object.fromEntries([...s.matchAll(/^([A-Z_]+) = '([^']+)'$/gm)].map(m=>[m[1],m[2]]));
  const restorer=raw("restore_inputs.py"),coordinator=raw("run_first_official.py"),freezer=raw("freeze_actual_plan.py"),wrapper=raw("run_first_replay.py.template"),helper=raw("replay_owned_module.py");
  const rc=constants(restorer),cc=constants(coordinator),fc=constants(freezer),wc=constants(wrapper),index=J("checkout_payload_index.json");
  check("literal",rc.REQUIREMENTS_SHA===pin("requirements.json").sha256&&rc.ORIGINAL_REQUIREMENTS_SHA===pin("requirements.json").sha256,"restorer requirements");
  check("literal",rc.CHECKOUT_INDEX_SHA===pin("checkout_payload_index.json").sha256&&rc.CHECKOUT_TREE===index.git_tree&&restorer.includes("CHECKOUT_INDEX_BYTES = "+pin("checkout_payload_index.json").bytes),"checkout index");
  check("literal",rc.DOWNLOADER_SHA===pin("helpers/download_bootstrap_artifacts.py").sha256&&rc.RUNTIME_RESTORER_SHA===pin("helpers/restore_runtime_portable.py").sha256,"runtime helper pins");
  check("literal",cc.PLAN_SHA===pin("plan.json").sha256,"coordinator plan literal");
  for(const [key,path]of Object.entries({TEMPLATE:"run_first_replay.py.template",SCOPE:"source_scope.py.inc",INPUT_INVENTORY:"frozen_inputs.json",PLAN_SEED:"plan_seed.json",ACCEPTANCE_BINDING:"actual_compile_acceptance.json",HELPER:"replay_owned_module.py",RECEIPT:"original_compile_evidence/compiler_stage_receipt.json",COMPILED_REPORT:"original_compile_evidence/compiled_only_report.json",INPUTS:named.execution_inputs_sha256,IMPORTS:named.inventory_sha256,ENDPOINTS:named.endpoint_plan_sha256,HARNESS:named.harness_sha256,ORIGINAL_READY:"original_compile_evidence/native_runtime_ready.json"}))check("literal",fc[key]===pin(path)?.sha256,"freezer "+key);
  check("literal",fc.SOURCE===plan.source_sha256&&fc.OBJECT===plan.object_sha256&&fc.COMPILER===plan.runtime.compiler_sha256&&fc.CHECKER===plan.runtime.checker_sha256,"target and tools");
  check("literal",wc.SOURCE_PLAN_SHA===pin(named.endpoint_plan_sha256).sha256&&wc.INVENTORY_SHA===pin(named.inventory_sha256).sha256&&wc.COMPILE_HARNESS_SHA===pin(named.harness_sha256).sha256&&wc.HELPER_SHA===pin("replay_owned_module.py").sha256,"wrapper original pins");
  check("literal",wc.ACCEPTED_REPORT_SHA===pin("reference/accepted_base_verification.json").sha256,"retained base acceptance");
  const guard=raw("original_hosted_compile_source/require_actual_dependencies.py"),scope=raw("source_scope.py.inc");
  check("guard",pin("original_hosted_compile_source/plan.json").sha256==="e589a8d0e3d7e94f33fd1d8f5182547d74cb6f7fdd844afdc4b7a422ee1e69ac"&&pin("original_hosted_compile_source/require_actual_dependencies.py").sha256==="c6863db4205016fffa71dadb09b410ae11efff57460cd34dce68ed3dab8b8dba","exact accepted dependency guard");
  check("guard",scope.includes("guard.require_dependencies(package, original)")&&scope.includes("PASS_ACTUAL_NUMERIC_BINDING")&&guard.includes("PASS_ACTUAL_NUMERIC_BINDING"),"same accepted metadata writer/consumer");
  check("helper",pin("replay_owned_module.py").sha256==="6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c","accepted helper exact");
  const inv=J(named.inventory_sha256),inputs=J(named.execution_inputs_sha256),endpoint=J(named.endpoint_plan_sha256),compiled=J("original_compile_evidence/compiler_stage_receipt.json"),report=J("original_compile_evidence/compiled_only_report.json"),binding=J("actual_compile_acceptance.json"),requirements=J("requirements.json"),strict=J("expected/plan.json");
  function selected(path,variables){for(const [name,obj]of Object.entries(variables)){const re=new RegExp("\\b"+name+"((?:\\[(?:'[^']+'|\\x22[^\\x22]+\\x22|[0-9]+)\\])+)","g");for(const m of raw(path).matchAll(re)){const keys=[...m[1].matchAll(/\[(?:'([^']+)'|"([^"]+)"|([0-9]+))\]/g)].map(x=>x[1]??x[2]??Number(x[3]));let v=obj;for(const key of keys){check("json_selector",v!==null&&typeof v==="object"&&Object.hasOwn(v,key),path+":"+name+"."+keys.join("."));v=v?.[key];}selectors.push({source:path,variable:name,path:keys,type:Array.isArray(v)?"array":v===null?"null":typeof v});}}}
  selected("freeze_actual_plan.py",{inventory:J("frozen_inputs.json"),seed:J("plan_seed.json"),binding,accepted:binding.independent_acceptance,descriptor:binding.independent_acceptance.descriptor,compiled,inputs,imports_inventory:inv,endpoint,report});
  selected("source_scope.py.inc",{original:J("original_hosted_compile_source/plan.json"),endpoint,inventory:inv,inputs,plan:strict,compiled});
  selected("run_first_official.py",{plan:{...plan,_package:"SOURCE_REVIEWED_CHECKOUT_PACKAGE"},inputs,inventory:inv,original:report,frozen:strict,requirements});
  selected("restore_inputs.py",{requirements,index});
  const b=coordinator.match(/    bindings = \{([\s\S]*?)\}\n    for key, value in bindings\.items\(\):/),fields=b?[...b[1].matchAll(/'([a-z_][a-z0-9_]*)':/g)].map(m=>m[1]):[];
  check("dispatch",fields.length===14&&new Set(fields).size===14,"14 actual digest consumer fields");
  for(const key of fields)check("dispatch",request.required_fields.includes(key),key);
  check("dispatch",request.required_fields.length===26&&coordinator.includes("need(review[key] == value and dispatch[key] == value"),"26 consumer fields checked");
  check("review_gate",coordinator.includes("review['metadata_freezer_source_reviewed'] is True")&&coordinator.includes("review['actual_compiled_inputs_reviewed'] is True"),"both combined source gates");
  check("provider",coordinator.includes("env.get('GITHUB_RUN_ATTEMPT') == '1'")&&coordinator.includes("env.get('GITHUB_EVENT_NAME') == 'push'")&&coordinator.includes("[row['sha'] for row in commit['parents']] == [dispatch['expected_parent']]"),"first push and single reviewed parent");
  check("provider",coordinator.includes("run['repository']['full_name'] == REPOSITORY")&&coordinator.includes("run['head_sha'] == head")&&coordinator.includes("run['path'] == plan['workflow_path']")&&coordinator.includes("run['head_branch'] == plan['branch']"),"actual provider identity");
  check("provider",coordinator.includes("listing['total_count'] < 100")&&coordinator.includes("len(matching) <= 1")&&coordinator.includes("all(row['id'] == int(run_text) for row in matching)"),"bounded no-repeat provider listing");
  const execute=coordinator.slice(coordinator.indexOf("def execute("),coordinator.indexOf("def main("));
  check("sequence",execute.indexOf("context(package, plan, evidence, state)")<execute.indexOf("ROOT.mkdir()")&&(execute.match(/\n    child\(/g)||[]).length===3,"preflight before three fixed children");
  check("sequence",execute.indexOf("EXACT_ACCEPTED_AND_COMPILED_BYTE_RESTORATION")<execute.indexOf("ACTUAL_METADATA_ONLY_FREEZE")&&execute.indexOf("ACTUAL_METADATA_ONLY_FREEZE")<execute.indexOf("FIRST_SAME_OBJECT_OFFICIAL_REPLAY_AND_ONE_IMPORTED_AUDIT"),"restore, metadata, official");
  check("sequence",execute.includes("(gate / 'plan.json').read_bytes() == (package / 'expected/plan.json').read_bytes()")&&execute.includes("(gate / 'run_first_replay.py').read_bytes() == (package / 'expected/run_first_replay.py').read_bytes()"),"actual expected bytes checked");
  check("sequence",coordinator.includes("need(not evidence.exists()")&&coordinator.includes("'no_automatic_retry': True")&&execute.includes("need(old_snapshot(inputs) == old"),"fresh attempt and protection checks");
  check("restorer",restorer.includes("len(rows) == len({x['path'] for x in rows}) == int('2832')")&&restorer.includes("len(contents) == int('1590')")&&restorer.includes("requirements['required_paths'] == int('2832')"),"all restoration count gates");
  check("restorer",restorer.includes("O_NOFOLLOW")&&restorer.includes("No dangling destination symlink")&&restorer.includes("'git_blob_transport_http_retries': 0"),"bounded exact local checkout retained");
  check("restorer",restorer.includes("EXACT_2832_SOURCE_BOUND_INPUTS_RESTORED")&&coordinator.includes("EXACT_2832_SOURCE_BOUND_INPUTS_RESTORED"),"restoration status writer/consumer");
  const workflow=raw("workflow_draft.yml");
  check("workflow",workflow.includes("permissions:\n  contents: read\n  actions: read\n")&&workflow.includes("persist-credentials: false")&&workflow.includes("cancel-in-progress: false"),"read-only workflow and noncancelling ownership");
  check("workflow",workflow.includes("branches: ["+plan.branch+"]")&&workflow.includes("PACKAGE: "+plan.package)&&workflow.includes('python3 -B -E "$PACKAGE/run_first_official.py" --package "$PACKAGE"'),"owned exact workflow");
  check("workflow",workflow.includes("if: always()")&&workflow.includes("actions/upload-artifact@v4")&&workflow.includes('python3 -B -E "$PACKAGE/print_retained_diagnostics.py" --package "$PACKAGE"'),"always diagnostics and complete archive");
  const contract=J("stdout_export_contract.json"),roles=[...raw("print_retained_diagnostics.py").matchAll(/^\s*\('([^']+)', (?:package|STATE|D|GATE|ATTEMPT) \/ /gm)].map(m=>m[1]);
  check("stdout",roles.length===25&&eq(roles,contract.fixed_roles.map(x=>x.role))&&contract.producer_sha256===pin("print_retained_diagnostics.py").sha256,"exact25 source roles");
  check("stdout",contract.maximum_file_bytes===4194304&&contract.maximum_total_bytes===16777216&&contract.chunk_bytes===3072,"accepted bounded framing");
  check("no_subject",manifest.subject_calls===0&&manifest.freezer_calls===0&&manifest.source_recompiles===0&&manifest.old_import_compiles===0&&manifest.old_proof_replays===0,"source-only declarations");
  return {schema:"p196-independent-existing-pool-first-official-source-checks-v1",checks:Object.values(categories).reduce((n,x)=>n+x,0),categories,failures,derivations,derivative_operations:derivations.reduce((n,x)=>n+x.operations,0),derivative_substitutions:derivations.reduce((n,x)=>n+x.substitutions,0),unchanged_functions:unchanged,actual_json_selectors:selectors,required_dispatch_digest_fields:fields,subject_calls:0,freezer_calls:0,compiler_calls:0,checker_calls:0,proof_calls:0,original_intake_calls:0};
}
return reviewExistingPoolOfficialSource;