function reviewCompactMembershipRepair(ctx, H, U) {
  const checks = [];
  function check(name, ok) { checks.push({name,pass:!!ok}); if (!ok) throw new Error(name); }
  const {oldSource, source, patch, record, request, manifest, files, entries, api, failureReceipt, failureLog} = ctx;
  check("source SHA", H(source) === "2be3a1042e72b0680d4ec9cafa1934b4bf70873a96dd33f4785d893bae6bea76");
  check("source UTF8 bytes", U(source).length === 3379);
  check("original SHA", H(oldSource) === "461bdbd24571578b17ee002f9253449fc39d7cfa569863d204445df3274747e9");
  check("original UTF8 bytes", U(oldSource).length === 3407);
  check("one old fragment", oldSource.split(patch.old).length === 2);
  check("one new fragment", source.split(patch.new).length === 2);
  check("exact forward", oldSource.replace(patch.old,patch.new) === source);
  check("exact inverse", source.replace(patch.new,patch.old) === oldSource);
  check("patch hashes", patch.original_sha256 === H(oldSource) && patch.repaired_sha256 === H(source));
  check("one replacement", patch.exact_replacements === 1 && patch.inverse_exact === true);
  const beforeOld = oldSource.indexOf(patch.old), beforeNew = source.indexOf(patch.new);
  check("unchanged prefix", oldSource.slice(0,beforeOld) === source.slice(0,beforeNew));
  check("unchanged suffix", oldSource.slice(beforeOld+patch.old.length) === source.slice(beforeNew+patch.new.length));
  check("same import", source.split("\n")[0] === oldSource.split("\n")[0]);
  const header = (s,n) => s.slice(s.indexOf("theorem "+n),s.indexOf(":= by",s.indexOf("theorem "+n)));
  for(const name of ["valid_for_native_DFA","falsified_by_reference"]) {
    check("unchanged type "+name, header(oldSource,name) === header(source,name));
    check("exact audit "+name, source.split("#print axioms "+name).length === 2);
  }
  check("second body unchanged", source.slice(source.indexOf("theorem falsified_by_reference")) === oldSource.slice(oldSource.indexOf("theorem falsified_by_reference")));
  check("only original declarations", (source.match(/^theorem /gm)||[]).length === 2 && (source.match(/^def /gm)||[]).length === 1);
  check("no placeholder or new axiom", !/\b(sorry|admit|axiom)\b/.test(source));
  check("explicit membership proposition", patch.new.includes("c ∈ rcCandidates N ∧ ¬ True"));
  check("exact simp proof", patch.new.includes("simpa only [falseRcKeys, List.mem_filter, decide_eq_true_eq] using hc"));
  check("false elimination", patch.new.includes("False.elim (hmembership.2 True.intro)"));
  check("accepted API hash", H(api) === "82e83389ca7d734441612d9c7e524d0edc6e11dd6fef8c630e735a173862ade2");
  check("accepted API size", U(api).length === 9751);
  check("accepted API definition", api.includes("noncomputable def falseRcKeys"));
  check("accepted membership theorem", api.includes("private theorem mem_falseRcKeys"));
  check("accepted exact simp pattern", api.includes("simp only [falseRcKeys, List.mem_filter, decide_eq_true_eq]"));
  check("same accepted validity API", api.includes("theorem separator_valid_for_native_DFA") && source.includes("rcases separator_valid_for_native_DFA reference (fun _ _ _ => True)"));
  check("actual failed receipt SHA", H(failureReceipt) === "4b0deb1d61847710e33ec8ae219e2ea84ca972173dd807f322dfcb9f0f6ca70a");
  check("actual failed log SHA", H(failureLog) === "7b513126bb8efb95df5d1e63e015ca3c605945fb575c32e0d0395ab741db690e");
  const failed = JSON.parse(failureReceipt);
  check("actual compiler error", failed.status === "COMPILER_ERROR");
  check("actual returncode one", failed.returncode === 1);
  check("actual failing membership branch", failureLog.includes("type mismatch") && failureLog.includes("c ∈ falseRcKeys fun x x x => True") && failureLog.includes("List.filter (fun x => decide ¬True)"));
  check("source record unchanged promises", record.theorem_statements_unchanged === true && record.remaining_proof_bytes_unchanged === true && record.imports_unchanged === true);
  check("source record scope", record.endpoint_count === 2 && record.accepted_imports === 84 && record.closure_modules === 85);
  check("source record source", record.source_sha256 === H(source) && record.source_bytes === U(source).length);
  check("source record original", record.previous_source_sha256 === H(oldSource) && record.original_failed_compile_receipt_sha256 === H(failureReceipt));
  check("source record original log", record.original_failed_compiler_log_sha256 === H(failureLog));
  check("source record failure identity", record.original_failed_run === 51828614641 && record.original_failed_job === 160231965402 && record.original_returncode === 1);
  check("no accepted failed proof", record.proof_acceptance === false && record.new_compiler_calls === 0 && record.new_official_replays === 0);
  check("successful sibling retained", record.successful_Characterization_must_not_repeat === true);
  check("request status", request.required_status === "PASS_COMPACT_TRANSITION_SEPARATOR_MEMBERSHIP_REPAIR_SOURCE");
  check("request scope", request.endpoint_count === 2 && request.exact_replacements === 1 && request.execution_authorized === false);
  check("request hash", request.source_sha256 === H(source) && request.original_source_sha256 === H(oldSource));
  check("manifest payload count", manifest.files.length === 9);
  check("manifest source only", manifest.status === "SOURCE_ONLY" && manifest.compiler_calls === 0 && manifest.checker_calls === 0 && manifest.proof_acceptance === false);
  const prefix = "reproduction/actual196_profile_compact_transition_separator_41ada/source_repair_0001/";
  const remote = new Map(entries.filter(e=>e.type==="file").map(e=>[e.path.slice(prefix.length),e]));
  check("ten exact paths", remote.size === 10 && Object.keys(files).length === 10);
  for (const row of manifest.files) {
    check("payload present "+row.path, typeof files[row.path] === "string");
    check("payload SHA "+row.path, H(files[row.path]) === row.sha256);
    check("payload bytes "+row.path, U(files[row.path]).length === row.bytes);
    check("remote size "+row.path, remote.get(row.path)?.size === row.bytes);
  }
  const expectedBlobs = {
    "ProfileCompactTransitionSeparator.lean.txt":"a38c4942ee7baa4b86ed5e7f8b3497ee2fc2e560",
    "source_record.json":"e44a7672e6a768f2c8fdc09ecae55ea5723220a1",
    "exact_proof_patch.json":"d2a5cb7cbfe3fcd54a89a77685e6c58b8b9eb629",
    "review_request.json":"5029f3263bffdcc32fa14aa550dc914590515ba1",
    "README.md":"28b6d7262d8f13b3b06df60c53b83d938ac335ba",
    "history/original_source.lean.txt":"9a49357d49721e16a406ae1f6c28065f0a779b7f",
    "history/original_compiler.log":"9311662a7d843ba23265a4766d5bf57cdd482f34",
    "history/original_compile_receipt.json":"cce1641da080f0ec82b7718173e9f8d8af6c51df",
    "references/accepted_ProfileCutSeparator.lean.txt":"093c14ec03127dce8a53fb3eb1821ccd11dea198",
    "source_manifest.json":"8e2c4d42cbdb098e3c3807b82d4f1f84b8abc27a"
  };
  for(const [path,git] of Object.entries(expectedBlobs)) {
    check("remote Git "+path, remote.get(path)?.sha === git);
    check("remote bytes "+path, remote.get(path)?.size === U(files[path]).length);
  }
  check("manifest SHA", H(files["source_manifest.json"]) === "d23784e066ccb07e5422b1fbeb13f0aec09c833277e11dd9d443ec7e3076e3f0");
  return {status:"PASS_COMPACT_TRANSITION_SEPARATOR_MEMBERSHIP_REPAIR_SOURCE",checks,check_count:checks.length,
    source_sha256:H(source),original_source_sha256:H(oldSource),accepted_api_sha256:H(api),
    original_failure_receipt_sha256:H(failureReceipt),original_failure_log_sha256:H(failureLog),
    exact_replacements:1,endpoint_count:2,accepted_imports:84,closure_modules:85,
    subject_compiler_calls:0,subject_checker_calls:0,original_log_reads:0,original_decodes:0,archive_calls:0,
    proof_acceptance:false};
}
