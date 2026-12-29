function observeHostedMarker1_3_11_15Parity0001PointerOnce(raw, binding, identity, utf8Bytes) {
  const result = {schema:"p196.original196.marker_1_3_11_15_parity_hosted0001.pointer_observation.v1",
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
    const integer = x => Number.isSafeInteger(x) && x >= 0;
    const canonical = x => x === null || typeof x !== "object" ? JSON.stringify(x) :
      Array.isArray(x) ? "["+x.map(canonical).join(",")+"]" :
      "{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",")+"}";
    const same = (a,b) => canonical(a) === canonical(b);
    need(binding.schema === "p196.original196.marker_1_3_11_15_parity_hosted0001.pointer_binding.v1" &&
      binding.status === "ROOT_RESERVED_ONE_SAVED_ORIGINAL_POINTER_OBSERVER" &&
      binding.execution_authorized === true && hex40(binding.Root_observer_reservation_commit) &&
      binding.original_invocations === 1 && binding.prior_observer_invocations === 0 &&
      binding.observer_invocation_limit === 1 && binding.reader_invocations === 0 &&
      binding.external_guard_closed_before_entry === true, "Distinct current observer reservation");
    const a=binding.actual;
    need(a && hex40(a.source_commit) && hex40(a.source_parent) &&
      integer(a.run_id) && a.run_id>0 && integer(a.job_id) && a.job_id>0 &&
      integer(a.export_job_id) && a.export_job_id>0 && a.job_id!==a.export_job_id &&
      a.attempt===1 && a.event==="push" &&
      a.branch==="research/41ada-original196-recurrent-product-continuation-hosted-0001" &&
      a.workflow_path===".github/workflows/research-41ada-original196-recurrent-product-continuation-hosted-0001.yml",
      "Exact current hosted product actual");
    need(binding.maximum_header_bytes === 8192 && binding.original.bytes<=4194304 &&
      raw.length<=4194304, "Exact original and pointer byte bounds");
    const subject={candidate_sha:a.source_commit,source_parent:a.source_parent,
      run_id:a.run_id,job_id:a.job_id,attempt:1,event:"push",branch:a.branch,
      workflow_path:a.workflow_path,job_name:"run-marker-1-3-11-15-parity"};
    const exported={...subject,job_id:a.export_job_id,job_name:"publish-marker-1-3-11-15-parity"};
    let start = 0;
    while (start < raw.length) {
      let end = raw.indexOf("\n", start);
      if (end < 0) end = raw.length;
      const line = raw.slice(start,end).replace(/\r$/, "");
      const match = /^(\d{4}-\d{2}-\d{2}T[^ ]+Z)\s+(.*)$/.exec(line);
      if (match && match[2].startsWith("{") && match[2].includes('"kind":"ORIGINAL196_MARKER_1_3_11_15_PARITY_HOSTED0001_POINTER"')) {
        const json = match[2], bytes = utf8Bytes(json).length;
        need(bytes <= 8192, "Pointer record exceeds bound");
        result.header_JSON_parses = 1;
        result.observation = {utf16_offset:start, timestamp:match[1],
          json_utf8_bytes:bytes, raw_json:json};
        const value = JSON.parse(json);
        result.observation.header = value;
        need(canonical(value) === json, "Exact producer canonical header; duplicate keys rejected");
        const hex40 = x => typeof x === "string" && /^[0-9a-f]{40}$/.test(x);
        const hex64 = x => typeof x === "string" && /^[0-9a-f]{64}$/.test(x);
        need(value.kind === "ORIGINAL196_MARKER_1_3_11_15_PARITY_HOSTED0001_POINTER" &&
          value.status === "IMMUTABLE_TRIAL_CUSTODY_CREATED_READBACK_PENDING" &&
          same(value.subject_actual,subject) && same(value.export_actual,exported), "Pointer kind/status/actuals");
        need(hex40(value.commit) && hex40(value.tree) &&
          value.parent === binding.actual.source_commit &&
          value.prefix === binding.expected_result_prefix, "Exact result publication scope");
        need(value.manifest && Number.isSafeInteger(value.manifest.bytes) &&
          value.manifest.bytes > 0 && value.manifest.bytes <= 4194304 &&
          hex40(value.manifest.git_blob) && hex64(value.manifest.sha256), "Whole manifest pin");
        need(value.result_JSON_parsed === false && value.proof_acceptance === false &&
          value.original196_resolved === false,
          "Byte custody only");
        need(value.publication_calls && Number.isSafeInteger(value.publication_calls.GET) &&
          value.publication_calls.GET >= 1 && value.publication_calls.GET <= 16 &&
          Number.isSafeInteger(value.publication_calls.blob) && value.publication_calls.blob >= 1 &&
          value.publication_calls.blob <= 3393 && value.publication_calls.tree === 1 &&
          value.publication_calls.commit === 1, "Exact bounded publication calls");
        result.status = "PASS_EXACT_SINGLE_POINTER_METADATA_ONLY";
        result.pointer = value;
        return result;
      }
      start = end + 1;
    }
    throw new Error("No exact hosted trial0001 pointer in complete saved original");
  } catch (error) {
    result.error = String(error && error.message || error);
    return result;
  }
}
