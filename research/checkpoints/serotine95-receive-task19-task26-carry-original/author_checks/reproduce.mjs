export function reproduce(texts, artifacts) {
  const common = text => {
    const module = {exports:{}};
    Function("module", text)(module);
    return module.exports;
  };
  const H = common(artifacts["hash_runtime.cjs"]).H;
  const checker = common(artifacts["check_source.cjs"]);
  const inputs = JSON.parse(artifacts["INPUTS.json"]);
  const inputChecks = inputs.references.map(ref => {
    const raw = texts[ref.alias];
    const actual = typeof raw === "string" ? H(raw) : null;
    return {alias:ref.alias, pass:actual !== null && actual.bytes === ref.bytes &&
      actual.sha256 === ref.sha256 && actual.git_blob === ref.git_blob};
  });
  if (inputChecks.some(row => !row.pass)) throw Error("A complete ordinary input pin is missing or wrong");
  const result = checker.check(texts, H);
  return {schema:"p196-task19-task26-receiver-returned-author-v1",
    source_commit:inputs.source_commit, binding_commit:inputs.binding_commit,
    input_checks_passed:inputChecks.length, input_checks_failed:0,
    source_checks_passed:result.checks_passed, source_checks_failed:result.checks_failed,
    checks_passed:inputChecks.length + result.checks_passed, checks_failed:result.checks_failed,
    input_checks:inputChecks, result,
    original_requests:0, original_parser_invocations:0, archive_requests:0,
    opaque_body_reads:0, native_processes:0, ref_mutations:0};
}
