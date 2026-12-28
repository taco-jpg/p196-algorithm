function observeThirdOverlayResultPointerOnce(raw, binding, identity, utf8Bytes) {
  const result = {schema:"p196.third_staged_c01_import_overlay_repair1.pointer_observation.v1",
    status:"FAILED_POINTER_OBSERVATION", header_JSON_parses:0, payload_JSON_parses:0,
    result_JSON_parses:0, original_requests:0, archive_calls:0, constructor_calls:0};
  try {
    const need = (ok, message) => { if (!ok) throw new Error(message); };
    need(typeof raw === "string" && typeof utf8Bytes === "function", "Saved original required");
    need(identity && identity.status === "EXACT_WHOLE_SAVED_UTF8_VERIFIED_BEFORE_ANY_HEADER_PARSE",
      "Whole saved original must be verified first");
    for (const key of ["bytes","sha256","git_blob"])
      need(identity[key] === binding.original[key], "Whole original identity " + key);
    need(binding.actual.source_commit === "775a1d1907ebca0352c2d229754100975b3ab36e" &&
      binding.actual.run_id === 52347405957 && binding.actual.job_id === 161905964764 && binding.actual.export_job_id === 161906673059 &&
      binding.actual.attempt === 1 && binding.actual.event === "push", "Exact actual Third overlay cohort");
    need(binding.maximum_header_bytes === 8192, "Exact pointer byte bound");
    let start = 0;
    while (start < raw.length) {
      let end = raw.indexOf("\n", start);
      if (end < 0) end = raw.length;
      const line = raw.slice(start,end).replace(/\r$/, "");
      const match = /^(\d{4}-\d{2}-\d{2}T[^ ]+Z)\s+(.*)$/.exec(line);
      if (match && match[2].startsWith('{"kind":"THIRD_STAGED_C01_IMPORT_OVERLAY_REPAIR1_RESULT_POINTER"')) {
        const json = match[2], bytes = utf8Bytes(json).length;
        need(bytes <= 8192, "Pointer record exceeds bound");
        result.header_JSON_parses = 1;
        result.observation = {utf16_offset:start, timestamp:match[1],
          json_utf8_bytes:bytes, raw_json:json};
        const value = JSON.parse(json);
        result.observation.header = value;
        const hex40 = x => typeof x === "string" && /^[0-9a-f]{40}$/.test(x);
        const hex64 = x => typeof x === "string" && /^[0-9a-f]{64}$/.test(x);
        need(value.kind === "THIRD_STAGED_C01_IMPORT_OVERLAY_REPAIR1_RESULT_POINTER" &&
          value.status === "IMMUTABLE_RESULT_CREATED_READBACK_PENDING" && value.protocol === binding.protocol, "Pointer kind/status");
        need(hex40(value.commit) && hex40(value.tree) &&
          value.parent === binding.actual.source_commit &&
          value.prefix === binding.expected_result_prefix, "Exact result publication scope");
        need(value.manifest && Number.isSafeInteger(value.manifest.bytes) &&
          value.manifest.bytes > 0 && value.manifest.bytes <= 1048576 &&
          hex40(value.manifest.git_blob) && hex64(value.manifest.sha256), "Whole manifest pin");
        need(value.subject_calls === 0 && value.Root_FULL === false,
          "Byte custody only");
        need(value.calls && Number.isSafeInteger(value.calls.GET) &&
          value.calls.GET >= 1 && value.calls.GET <= 16 &&
          Number.isSafeInteger(value.calls.blob) && value.calls.blob >= 1 &&
          value.calls.blob <= 2048 && value.calls.tree === 1 &&
          value.calls.commit === 1, "Exact bounded publication calls");
        result.status = "PASS_EXACT_SINGLE_POINTER_METADATA_ONLY";
        result.pointer = value;
        return result;
      }
      start = end + 1;
    }
    throw new Error("No exact Third overlay pointer in complete saved original");
  } catch (error) {
    result.error = String(error && error.message || error);
    return result;
  }
}
