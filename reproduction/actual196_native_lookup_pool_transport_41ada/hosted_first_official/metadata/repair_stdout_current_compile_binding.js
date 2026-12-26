function repairPoolStdoutCompileBinding(beforeRaw, decoderContractRaw) {
  const before = JSON.parse(beforeRaw);
  const decoder = JSON.parse(decoderContractRaw);
  if (before.original_compiled_evidence !== null ||
      before.genuine_strict_acceptance_bound !== false ||
      before.current_actual_compile_source_run_job !== null)
    throw Error("Unexpected preserved parent metadata");
  if (decoder.genuine_strict_acceptance_bound !== true ||
      decoder.original_compiled_evidence === null ||
      decoder.current_actual_compile_source_run_job === null)
    throw Error("Genuine decoder contract binding is required");
  before.original_compiled_evidence = decoder.original_compiled_evidence;
  before.genuine_strict_acceptance_bound = true;
  before.current_actual_compile_source_run_job = decoder.current_actual_compile_source_run_job;
  return JSON.stringify(before, null, 2) + "\n";
}
function invertPoolStdoutCompileBinding(correctedRaw) {
  const before = JSON.parse(correctedRaw);
  before.original_compiled_evidence = null;
  before.genuine_strict_acceptance_bound = false;
  before.current_actual_compile_source_run_job = null;
  return JSON.stringify(before, null, 2) + "\n";
}
