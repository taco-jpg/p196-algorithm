// Original immutable metadata comparisons only. No target calls.
export const validate = function(data,H,U){
 const checks=[];function ok(value,label){checks.push({label,pass:!!value});if(!value)throw Error(label);}
 const {requirements:req,original_requirements:old,strict,plan,coordinator,restorer,printer,workflow,compiled,receipt,inventory}=data;
 ok(req.destinations.length===973&&Object.keys(req.contents).length===638,"exact973 source-bound paths/638 contents");
 const byPath=new Map(req.destinations.map(r=>[r.path,r]));
 ok(byPath.size===973,"unique destinations");
 for(const row of old.destinations)ok(JSON.stringify(byPath.get(row.path))===JSON.stringify(row),"original destination unchanged "+row.path);
 for(const[hash,row]of Object.entries(old.contents))ok(JSON.stringify(req.contents[hash])===JSON.stringify(row),"original payload descriptor unchanged "+hash);
 for(const row of req.destinations){
  const c=req.contents[row.content_key];
  ok(c&&row.sha256===row.content_key&&c.sha256===row.sha256&&c.bytes===row.bytes,"exact restored content "+row.path);
  ok(row.path.startsWith(req.workspace_root+"/")&&!row.path.split("/").includes("..")&&!row.path.includes("\\"),"canonical restored path "+row.path);
 }
 ok(!req.destinations.some(row=>row.path===req.new_runtime_destination||row.path.startsWith(req.new_runtime_destination+"/")),"fresh runtime output disjoint from every restored input");
 ok(byPath.get(req.original_runtime_ready.path).sha256===req.original_runtime_ready.sha256&&req.original_runtime_ready.sha256==="a44e3977b965738a1e6634c8e94c863183d35771e8f1889b8ca9fba7d07a6a7c","original READY explicitly restored");
 const complete={...Object.fromEntries(old.destinations.map(r=>[r.path,r.sha256]))};
 const target=req.workspace_root+"/"+strict.modules[0].source;complete[target]=plan.source_sha256;
 ok(JSON.stringify(Object.entries(complete).sort())===JSON.stringify(Object.entries(receipt.protected_inputs_before).sort())&&JSON.stringify(receipt.protected_inputs_before)===JSON.stringify(receipt.protected_inputs_after),"complete original820 compile map exact");
 ok(receipt.status==="COMPILER_SUCCESS"&&receipt.returncode===0&&receipt.object_sha256===plan.object_sha256&&receipt.object_bytes===92000,"genuine accepted original compile");
 ok(strict.modules.length===1&&strict.endpoint_count===3&&Object.keys(strict.accepted_module_pins).length===79&&Object.keys(strict.closures.ProfileRankSoundness).length===80,"one new Rank module/three endpoints and exact79/80");
 ok(JSON.stringify(strict.closures.ProfileRankSoundness)===JSON.stringify(Object.fromEntries(Object.entries(compiled.complete_closure).sort(([a],[b])=>a<b?-1:a>b?1:0))),"expected closure is original compiled closure");
 for(const row of inventory.modules)ok(strict.accepted_module_pins[row.module].source===row.source_sha256&&strict.accepted_module_pins[row.module].object===row.object_sha256,"unchanged accepted pair "+row.module);
 ok(Object.keys(strict.files).length===944&&plan.official_plan_files===944&&plan.actual_official_expected_protection_entries===1102,"944 relative plus158 absolute exact expected protection keys");
 for(const[path,pin]of Object.entries(strict.files)){const row=byPath.get(req.workspace_root+"/"+path);ok(row&&pin.sha256===row.sha256&&pin.bytes===row.bytes,"expected frozen input restored "+path);}
 for(const[path,hash]of Object.entries(complete))ok(strict.files[path.slice(req.workspace_root.length+1)]?.sha256===hash,"original compile protection in expected plan "+path);
 ok(plan.object_sha256==="df60ca48a7852a4ab5520d4792a1cc6886034a5dc302dc0578fb38321383166a"&&plan.object_bytes===92000,"no object substitution");
 ok(plan.address_space_limit_bytes===8589934592&&plan.per_stage_timeout_seconds===1200&&plan.official_wrapper_outer_timeout_seconds===2460&&plan.lean_threads===1,"original strict caps");
 ok(plan.actual_freezer_receipt===null&&plan.actual_official_run===null&&plan.actual_official_receipt===null,"no invented actual freeze or official result");
 ok(coordinator.includes("PLAN_SHA = '"+H(data.plan_text)+"'"),"exact hosted plan literal");
 ok(restorer.includes("REQUIREMENTS_SHA = '"+H(data.requirements_text)+"'"),"exact requirements literal");
 ok(H(data.strict_text)===plan.official_plan_sha256&&H(data.wrapper)===plan.wrapper_sha256,"expected actual metadata bytes pinned");
 ok(!/[^\x00-\x7f]/.test(data.strict_text),"Python and JS expected JSON ASCII serialization compatible");
 ok(coordinator.includes("official_wrapper_invocations'] = 1")&&coordinator.includes("metadata_freezer_invocations'] = 1"),"single new metadata freeze and official invocation");
 ok(!coordinator.includes("compile_new_module.py")&&!coordinator.includes("lake build"),"coordinator has no compiler or build invocation");
 ok(coordinator.includes("invocation['fresh_endpoint_audits'] == 3")&&coordinator.includes("'module_count': 1, 'endpoint_count': 3"),"exact fresh three-endpoint audits");
 ok(coordinator.includes("re.fullmatch(r'[0-9]{1,20}', values[0])")&&restorer.includes("re.fullmatch(r'[0-9]{1,20}', values[0])"),"bounded decimal HTTP metadata");
 ok(workflow.includes("contents: read")&&workflow.includes("actions: read")&&!workflow.includes("contents: write"),"read-only CI token");
 ok(workflow.includes("cancel-in-progress: false")&&workflow.includes("timeout-minutes: 80"),"retained bounded concurrency");
 ok(workflow.includes('python3 -B -E "$PACKAGE/print_retained_diagnostics.py" --package "$PACKAGE"'),"same-job original diagnostics source");
 ok(workflow.includes("hosted_runtime/NATIVE_RUNTIME_READY.json")&&workflow.includes("hosted_official_runtime/NATIVE_RUNTIME_READY.json"),"both runtime histories retained");
 ok(printer.includes("MAX_FILE_BYTES = 2 * 1024 * 1024")&&printer.includes("MAX_TOTAL_BYTES = 8 * 1024 * 1024")&&printer.includes("CHUNK_BYTES = 3072"),"unchanged bounded stdout custody");
 ok(!/\b(?:subprocess|urllib|requests|zipfile|tarfile)\b/.test(printer),"diagnostics no process/network/archive access");
 ok(!coordinator.includes("p196_z_compile_operations_independent_review"),"no obsolete external review write exception");
 return{checks,summary:{status:"PASS_SOURCE_ONLY_METADATA_CORRESPONDENCE_NOT_EXECUTION",checks_passed:checks.length,requirements:973,payloads:638,original_paths:819,original_compile_keys:820,accepted_imports:79,closure:80,expected_plan_files:944,expected_invocation_keys:1102,source_compiles:0,freezer_calls:0,wrapper_calls:0,restoration_calls:0,AST_calls:0,YAML_calls:0,proof_calls:0,archive_calls:0,controls:0,native_queries:0}};
};
