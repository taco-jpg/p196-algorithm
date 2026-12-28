// @exec: {"yield_time_ms": 1000, "max_output_tokens": 1000}
// Frozen launch body. Root supervises functions.wait directly outside this cell.
// Root must first publish/read back the reservation and exact tool-call record.
const scope = "rootOriginal196ReachableFilter36SparseRepairV8Trial0003";
if (load(scope + "Attempted") !== undefined)
  throw new Error("This reserved V8 launch is permanently closed");
store(scope + "Attempted", true);
store(scope + "Phase", "CLAIMED_BEFORE_VALIDATION");
let phase = "VALIDATION";
try {
  const prepared = load(scope + "Prepared");
  if (!prepared || prepared.schema !== "p196.original196.reachable_filter36_sparse_repair.V8_launch_input.recovered_inputs.v1" ||
      prepared.status !== "ROOT_RESERVED_EXACT_REACHABLE_FILTER36_SPARSE_REPAIR_TRIAL0003_AFTER_INPUT_RECOVERY" ||
      prepared.durable_attempt_claim_readback_pass !== true ||
      prepared.source_and_input_preflight_pass !== true ||
      prepared.attempt !== 1)
    throw new Error("Exact durable Root launch preparation required");
  const metadataHash = eval(load("rootHashModuleCode") + ";({describe})");
  function matchPin(actual, expected, name) {
    if (!expected || actual.bytes !== expected.bytes ||
        actual.sha256 !== expected.sha256 || actual.git_blob !== expected.git_blob)
      throw new Error(name + " exact whole-byte pin");
  }
  // Root's surrounding tool-call record binds this stored text to the exact
  // body actually supplied to functions.exec. This check alone cannot do that.
  const launchRaw = load(scope + "LaunchSource");
  const adapterRaw = load(scope + "AdapterSource");
  const codecRaw = load(scope + "CodecSource");
  if (typeof launchRaw !== "string" || typeof adapterRaw !== "string" ||
      typeof codecRaw !== "string") throw new Error("Complete frozen source texts required");
  matchPin(metadataHash.describe(launchRaw), prepared.outerControl.controller_source, "launch");
  matchPin(metadataHash.describe(adapterRaw), prepared.outerControl.trial_adapter_source, "adapter");
  matchPin(metadataHash.describe(codecRaw), prepared.outerControl.codec_bundle_source, "codec");
  if (prepared.outerControl.reservation_commit !== prepared.binding.reservation_commit ||
      prepared.outerControl.outer_termination_armed !== true ||
      Date.now() >= prepared.outerControl.absolute_deadline_epoch_ms)
    throw new Error("Current armed reservation and deadline required");
  // Reuse the completed recovery0002 envelope and exact final receipt.
  // Its historical next_trial_scope remains trial0002; only a distinct Root
  // trial0003 reservation authorizes this launch. No input is recovered or reparsed.
  const recovered = load("rootOriginal196SavedInputRecovery0002Recovered");
  const recoveryPublication = load("rootOriginal196SavedInputRecovery0002ParseReceiptPublication");
  if (!recovered || recovered.status !== "PASS_EXACT_RECOVERED_OBJECTS_NO_MATHEMATICAL_ACCEPTANCE" ||
      recovered.scope_closed !== true || recovered.receipt.scope !== "rootOriginal196SavedInputRecovery0002" ||
      recovered.receipt.recovery_parse_count.original_result !== 1 ||
      recovered.receipt.recovery_parse_count.physical !== 1 ||
      recovered.receipt.retained_parsed_objects_survived !== false ||
      !recoveryPublication || recoveryPublication.readback_pass !== true ||
      recoveryPublication.commit !== prepared.admission_metadata.recovery_receipt_commit ||
      recoveryPublication.record_git_blob !== prepared.admission_metadata.recovery_receipt_record ||
      recovered.receipt.Root_reservation_commit !== prepared.admission_metadata.recovery_reservation_commit ||
      recovered.receipt.claim_commit !== prepared.admission_metadata.recovery_claim_commit)
    throw new Error("Exact completed separately reserved input recovery required");
  matchPin(recovered.receipt.result_identity, prepared.admission_metadata.result_identity, "recovered result");
  matchPin(recovered.receipt.physical_identity, prepared.admission_metadata.physical_identity, "recovered physical");
  const result = recovered.result, physical = recovered.physical;
  const admission = { ...prepared.admission_metadata, result, physical };
  phase = "SOURCE_DEFINITION";
  store(scope + "Phase", phase);
  const makeCodec = eval(codecRaw + "\n;makeExactSymbolEightV8Codec");
  const makeTrial = eval(adapterRaw + "\n;makeOriginal196ReachableFilter36SparseRepairV8Trial");
  phase = "FACTORY_ENTRY";
  store(scope + "Phase", phase);
  const instance = makeTrial({
    codec: makeCodec(), admission, outerControl: prepared.outerControl
  });
  phase = "TRIAL_ENTRY";
  store(scope + "Phase", phase);
  const returned = instance.runOnce(prepared.binding, prepared.policy);
  // Preserve the entire returned envelope, including canonical_raw, once.
  // It is still unverified until Root hashes and publishes complete bytes.
  store(scope + "Returned", returned);
  store(scope + "Phase", "RETURNED_PENDING_WHOLE_HASH_AND_IMMUTABLE_CUSTODY");
  text({
    scope, status: "RETURNED_PENDING_WHOLE_HASH_AND_IMMUTABLE_CUSTODY",
    trial_status: returned.status, bytes: returned.bytes,
    result_identity: null, proofAcceptance: false
  });
} catch (error) {
  store(scope + "Failure", {
    phase, name: String(error?.name || "Error").slice(0, 128),
    message: String(error?.message || error).slice(0, 2048),
    scope_closed: true, accepted_output: false, automatic_retry: false
  });
  store(scope + "Phase", "THREW_WITHOUT_ACCEPTED_OUTPUT");
  throw error;
}
