function validateRankExactnessContinuation(files, sha256, byteLength) {
  const checks=[];
  function check(name,value){checks.push({name,pass:!!value});if(!value)throw Error(name);}
  const json=p=>JSON.parse(files[p]);
  const parents={
    coordinator:["history/accepted_joint_hosted/run_first_compile.py","templates/run_first_compile.py.template"],
    installer:["history/accepted_joint_hosted/install_new_source.py","templates/install_new_source.py.template"],
    guard:["history/accepted_joint_hosted/require_actual_dependencies.py","require_actual_dependencies.py"],
    restorer:["history/accepted_rank_hosted/restore_inputs.py","templates/restore_inputs.py.template"],
    workflow:["history/accepted_rank_hosted/workflow.yml.draft","workflow.yml.draft"],
    printer:["history/accepted_rank_hosted/print_retained_diagnostics.py","print_retained_diagnostics.py"]
  };
  for(const[name,[parent,output]]of Object.entries(parents)){
    const d=json("derivations/"+name+".json");let text=files[parent];
    check(name+" original hash",sha256(text)===d.parent_sha256);
    for(const edit of d.edits){
      check(name+" step prior "+edit.label,sha256(text)===edit.before_sha256);
      const positions=[];for(let at=0;;){const p=text.indexOf(edit.before,at);if(p<0)break;positions.push(p);at=p+edit.before.length;}
      check(name+" literal occurrences "+edit.label,JSON.stringify(positions)===JSON.stringify(edit.positions)&&positions.length===edit.occurrences);
      text=text.split(edit.before).join(edit.after);
      check(name+" step hash "+edit.label,sha256(text)===edit.after_sha256);
    }
    check(name+" full forward",text===files[output]&&sha256(text)===d.output_sha256&&d.operation_count===d.edits.length);
    for(const edit of [...d.edits].reverse())for(const p of [...edit.result_positions].reverse()){
      check(name+" inverse substring "+edit.label,text.slice(p,p+edit.after.length)===edit.after);
      text=text.slice(0,p)+edit.before+text.slice(p+edit.after.length);
    }
    check(name+" full inverse",text===files[parent]);
  }
  const originalManifest=json("history/unbound_preparation/source_manifest.json");
  check("Original preparation manifest has 23 payloads",originalManifest.files.length===23);
  for(const row of originalManifest.files){const raw=files["history/unbound_preparation/"+row.path];check("Unchanged original preparation "+row.path,typeof raw==="string"&&sha256(raw)===row.sha256&&byteLength(raw)===row.bytes);}
  const originalContract=json("history/unbound_preparation/dependency_contract.unbound.json");
  check("Original composition source unchanged",sha256(files["history/unbound_preparation/ProfileRankExactness.lean.txt"])===originalContract.source_sha256&&byteLength(files["history/unbound_preparation/ProfileRankExactness.lean.txt"])===3987);
  check("Original eight compiled evidence aliases retained",originalContract.known_evidence_aliases.length===8);
  check("Original 832 input rows",json("history/unbound_preparation/harness/execution_inputs.unbound.json").protected_files.length===832);
  check("Original 81-module graph",json("history/unbound_preparation/harness/import_inventory.unbound.json").modules.length===81);
  const contract=json("binding_contract.json"),binding=json("dependency_binding.unbound.json"),acceptance=json("acceptance_contracts.unbound.json");
  check("Actual accepted Rank only",contract.genuine_accepted_imports_now===80&&contract.actual_depth_acceptance===null&&binding.depth_actual_acceptance===null&&acceptance.groups.depth.primary_sha256===null&&acceptance.groups.depth.independent_review_sha256===null);
  check("All nine Depth evidence roles unbound",Object.keys(binding.groups.depth).length===9&&Object.values(binding.groups.depth).every(x=>x===null));
  const rankLocators=json("rank_actual_evidence_locators.json").roles;
  for(const[role,pin]of Object.entries(binding.groups.rank)){const raw=files[pin.path];check("Original Rank role "+role,sha256(raw)===pin.sha256&&byteLength(raw)===pin.bytes&&rankLocators[role].sha256===pin.sha256&&/^[a-f0-9]{40}$/.test(rankLocators[role].git_blob)&&/^[a-f0-9]{40}$/.test(rankLocators[role].commit)&&rankLocators[role].path.startsWith("reproduction/"));}
  const rank=json(binding.groups.rank.primary.path),review=json(binding.groups.rank.independent_review.path);
  check("Original Rank acceptance scope",rank.status==="PASS"&&rank.fresh_kernel_replays===1&&rank.fresh_endpoint_audits===3&&rank.accepted_dependency_modules===79);
  check("Exact independent Rank acceptance",review.primary_sha256===binding.groups.rank.primary.sha256&&review.official_receipt_sha256===binding.groups.rank.official.sha256&&review.invocation_receipt_sha256===binding.groups.rank.invocation.sha256&&review.status.startsWith("PASS_"));
  const endpoint=json("history/unbound_preparation/harness/endpoint_plan.json");
  check("Unchanged three endpoints",endpoint.module_count===1&&endpoint.endpoint_count===3&&endpoint.endpoints.length===3);
  check("Original source-only review bytes",sha256(files["history/unbound_preparation/source_api_review.json"])===endpoint.source_api_review_sha256);
  check("Original Root source-preparation review",sha256(files["history/root_unbound_compile_preparation_review.json"])==="bcd626a115dea94fb7e86f09eb06eb3e7361ea75d2687327009d78b683cb8c95");
  check("No actual target executables present",["plan.json","requirements.json","run_first_compile.py","install_new_source.py","restore_inputs.py","dispatch.json","compile_source/first_compile_contract.json"].every(p=>!(p in files)));
  check("No actual workflow path",Object.keys(files).every(p=>!p.startsWith(".github/")));
  check("No invented target results",Object.values(contract.future_first_compile).every(x=>x===null)&&contract.actual_complete_protection_count===null&&contract.actual_distinct_payloads===null);
  check("Original helpers unchanged",sha256(files["helpers/download_bootstrap_artifacts.py"])==="849c5af056ea3109434e10fc860ef4ce307191a27b0fc57034136f3a75a3955a"&&sha256(files["helpers/restore_runtime_portable.py"])==="2f981499b888b7aa2e7ba33260f1bd1dc626c5e4688132e196874bc72ee4377b");
  const coordinator=files["templates/run_first_compile.py.template"];
  check("Exact target direct-import field",coordinator.includes("direct == inventory['direct_p196_imports'] =="));
  check("Only original direct imports",coordinator.includes("['P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileRankSoundness',\n          'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileReachDepth']"));
  check("Source size checked twice",coordinator.split("plan['source_sha256'], 3987").length===3&&!coordinator.includes("4829"));
  check("Safe numeric HTTP error retained",coordinator.includes("'http_status': error.code if isinstance(error, urllib.error.HTTPError) else None"));
  check("Source/API review reused rather than executed",contract.source_API_review_repeated===false);
  check("Binder and renderer unexecuted",contract.metadata_binder_calls===0&&contract.renderer_calls===0);
  check("All target operations zero",["restoration_calls","AST_calls","compiler_calls","checker_calls","old_proof_replays","controls","native_queries","ref_changes"].every(k=>contract[k]===0));
  check("Printer bounds",files["print_retained_diagnostics.py"].includes("MAX_FILE_BYTES = 2 * 1024 * 1024")&&files["print_retained_diagnostics.py"].includes("MAX_TOTAL_BYTES = 8 * 1024 * 1024"));
  return {schema:"p196-rank-exactness-continuation-metadata-validation-v1",status:"PASS_SOURCE_METADATA_ONLY_DEPTH_UNBOUND",checks:checks.length,results:checks,source_program_calls:0,source_API_review_repeated:false,AST_calls:0,metadata_binder_calls:0,renderer_calls:0,restoration_calls:0,compiler_calls:0,checker_calls:0,proof_calls:0,controls:0,native_queries:0,ref_changes:0};
}