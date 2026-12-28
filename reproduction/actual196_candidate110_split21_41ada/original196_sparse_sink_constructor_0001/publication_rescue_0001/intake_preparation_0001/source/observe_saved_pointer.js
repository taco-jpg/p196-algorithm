function observeOriginal196PublicationRescuePointerOnce(raw, binding, identity, utf8Bytes) {
  const result = {schema:"p196.original196.publication_rescue.pointer_observation.v1",
    status:"FAILED_POINTER_OBSERVATION", header_JSON_parses:0, payload_JSON_parses:0,
    result_JSON_parses:0, original_requests:0, archive_calls:0, constructor_calls:0};
  try {
    const need = (ok, message) => { if (!ok) throw new Error(message); };
    need(typeof raw === "string" && typeof utf8Bytes === "function", "Saved original required");
    need(identity && identity.status === "EXACT_WHOLE_SAVED_UTF8_VERIFIED_BEFORE_ANY_HEADER_PARSE",
      "Whole saved original must be verified first");
    for (const key of ["bytes","sha256","git_blob"])
      need(identity[key] === binding.original[key], "Whole original identity " + key);
    const hex40 = x => typeof x === "string" && /^[0-9a-f]{40}$/.test(x);
    const hex64 = x => typeof x === "string" && /^[0-9a-f]{64}$/.test(x);
    const positive = x => Number.isSafeInteger(x) && x > 0;
    need(binding.schema === "p196.original196.publication_rescue.pointer_binding.v1" &&
      binding.scope_id === "original196-publication-rescue-0001" &&
      binding.source_only === false && binding.protocol === null,
      "Exact inactive-source-derived current binding");
    need(binding.entry && binding.entry.state === "ATTEMPTED_CLOSED_NO_RETRY" &&
      binding.entry.authorized === true && binding.entry.ordinal === 1 &&
      binding.entry.maximum_invocations === 1 && binding.entry.retry_budget === 0 &&
      hex40(binding.entry.Root_reservation_commit),
      "Durable separately reserved current observer entry required");
    const actual = binding.actual;
    need(actual && hex40(actual.source_commit) &&
      actual.source_parent === "6c4a0ffb998e82c86d8cd263a720acac3ba128b5" &&
      positive(actual.run_id) && positive(actual.job_id) &&
      actual.attempt === 1 && actual.event === "push" &&
      actual.branch === "research/41ada-original196-publication-rescue-0001" &&
      actual.workflow_path === ".github/workflows/research-41ada-original196-publication-rescue-0001.yml" &&
      actual.job_name === "rescue-publication" &&
      !["d73c9adf90e652aef38f9a7d6d8652e1d0003af7","1373ae26eebb2d6d290f18fde1ed03d2a130755e"].includes(actual.source_commit) &&
      ![52339558976,52345560648].includes(actual.run_id),
      "Exact distinct current rescue tuple");
    need(binding.expected_result_prefix === "reproduction/actual196_candidate110_split21_41ada/original196_sparse_sink_constructor_0001/publication_rescue_0001/recovery_results_0001",
      "Source-owned result prefix");
    need(positive(identity.bytes) && hex40(identity.git_blob) && hex64(identity.sha256) &&
      utf8Bytes(raw).length === identity.bytes, "Exact whole saved UTF8 length");
    need(binding.maximum_header_bytes === 8192, "Exact pointer byte bound");
    let start = 0;
    while (start < raw.length) {
      let end = raw.indexOf("\n", start);
      if (end < 0) end = raw.length;
      const line = raw.slice(start,Math.min(end,start+8320)).replace(/\r$/, "");
      const match = /^(\d{4}-\d{2}-\d{2}T[^ ]{1,64}Z) +(.*)$/.exec(line);
      if (match && (match[2].startsWith('{"kind":"ORIGINAL196_PUBLICATION_RESCUE_POINTER"') ||
                    match[2].startsWith('{"kind":"ORIGINAL196_PUBLICATION_RESCUE_FAILURE"'))) {
        need(end-start <= 8320, "Complete bounded pointer or failure line required");
        const json = match[2], bytes = utf8Bytes(json).length;
        need(bytes <= 8192, "Pointer record exceeds bound");
        result.header_JSON_parses = 1;
        result.observation = {utf16_offset:start, timestamp:match[1],
          json_utf8_bytes:bytes, raw_json:json};
        const value = JSON.parse(json);
        result.observation.header = value;
        need(value && typeof value === "object" && !Array.isArray(value) &&
          !Object.prototype.hasOwnProperty.call(value,"protocol"), "Source-owned wire object without protocol field");
        if (value.kind === "ORIGINAL196_PUBLICATION_RESCUE_FAILURE") {
          need(value.status === "FAILED_OR_UNKNOWN_CLOSED_NO_RETRY" &&
            typeof value.phase === "string" && value.phase.length > 0 &&
            typeof value.error_class === "string" &&
            value.automatic_retry === false && value.prior_POST_outcomes_not_reclassified === true &&
            value.all_available_raw_evidence_retained === true && value.proof_acceptance === false &&
            ["constructor_calls","compiler_calls","original_calls","observer_calls","decoder_calls","ref_mutations"]
              .every(key => value[key] === 0), "Exact diagnostics-only current failure record");
          result.status = "OBSERVED_CURRENT_RESCUE_FAILURE_METADATA_ONLY";
          result.failure = value;
          result.result_publication_admitted = false;
          result.failure_phase_is_reported_metadata_only = true;
          return result;
        }
        need(value.kind === "ORIGINAL196_PUBLICATION_RESCUE_POINTER" &&
          value.status === "IMMUTABLE_RESCUE_CUSTODY_CREATED_READBACK_PENDING",
          "Pointer kind/status");
        need(hex40(value.commit) && hex40(value.tree) &&
          value.parent === binding.actual.source_commit &&
          value.prefix === binding.expected_result_prefix, "Exact result publication scope");
        need(value.manifest && Number.isSafeInteger(value.manifest.bytes) &&
          value.manifest.bytes > 0 && value.manifest.bytes <= 4194304 &&
          hex40(value.manifest.git_blob) && hex64(value.manifest.sha256), "Whole manifest pin");
        need(value.subject_calls === 0 && value.result_semantics_admitted === false &&
          value.proof_acceptance === false, "Byte custody only");
        need(value.calls && Object.keys(value.calls).length === 4 &&
          Number.isSafeInteger(value.calls.GET) && value.calls.GET >= 1 && value.calls.GET <= 16 &&
          Number.isSafeInteger(value.calls.blob) && value.calls.blob >= 1 &&
          value.calls.blob <= 3393 && value.calls.tree === 1 &&
          value.calls.commit === 1, "Exact bounded publication calls");
        need(value.copy_calls && Object.keys(value.copy_calls).length === 3 &&
          ["metadata_GET","archive_API_GET","signed_redirect_GET"].every(key => value.copy_calls[key] === 1),
          "Exact separately reserved rescue copy counters");
        need(["COMPLETE_PRIOR_COPY_VERIFIED_BYTES_ONLY","DIAGNOSTICS_ONLY_PRIOR_COPY_NOT_ADMITTED"]
          .includes(value.admission_status), "Explicit byte admission or diagnostics-only disposition");
        result.result_publication_admitted = false;
        result.manifest_and_parts_readback_pending = true;
        result.status = "PASS_EXACT_SINGLE_POINTER_METADATA_ONLY";
        result.pointer = value;
        return result;
      }
      start = end + 1;
    }
    throw new Error("No exact current rescue pointer or failure record in complete saved original");
  } catch (error) {
    result.error = String(error && error.message || error);
    return result;
  }
}
