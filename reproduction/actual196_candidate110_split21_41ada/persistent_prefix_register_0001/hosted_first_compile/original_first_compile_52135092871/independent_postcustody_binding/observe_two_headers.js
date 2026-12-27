function observePersistentPrefixTwoHeaders(raw, expected, pinText) {
  if (typeof raw !== "string" || typeof pinText !== "function") throw new Error("Invalid observer arguments");
  const whole = pinText(raw);
  for (const field of ["bytes", "sha256", "git_blob"]) {
    if (whole[field] !== expected.raw[field]) throw new Error("Whole original identity mismatch: " + field);
  }
  const order = ["whole_raw_identity_verified"];
  const headers = [];
  let offset = 0, lineNumber = 1;
  while (offset < raw.length && headers.length < 2) {
    let end = raw.indexOf("\n", offset);
    if (end === -1) end = raw.length;
    let line = raw.slice(offset, end);
    if (line.endsWith("\r")) line = line.slice(0, -1);
    const m = /^(\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z) (\{.*\})$/.exec(line);
    if (m) {
      const tokens = [...m[2].matchAll(/"kind"\s*:\s*"(OWNED_[A-Z_]+)"/g)];
      if (tokens.length > 0) {
        if (tokens.length !== 1) throw new Error("Ambiguous metadata kind token");
        const kind = tokens[0][1];
        const wanted = headers.length === 0 ? [expected.scope.first_kind] : expected.scope.second_kinds;
        if (!wanted.includes(kind)) throw new Error("Unexpected protocol line before required two headers: " + kind);
        const lineIdentity = pinText(line);
        if (lineIdentity.bytes > expected.required_fields.maximum_header_bytes_each) throw new Error("Header exceeds reviewed bound");
        const value = JSON.parse(m[2]);
        if (!value || typeof value !== "object" || Array.isArray(value) || value.kind !== kind) throw new Error("Invalid metadata object");
        if (headers.length === 0) {
          for (const [key, wantedValue] of Object.entries(expected.scope.first_required_fields)) {
            if (value[key] !== wantedValue) throw new Error("Begin header mismatch: " + key);
          }
        } else {
          if (value.role !== expected.scope.second_role || value.path !== expected.scope.second_path) throw new Error("Second header role/path mismatch");
        }
        headers.push({line_number:lineNumber, utf16_offset:offset, timestamp:m[1], kind, raw_line:line, raw_json:m[2], line_identity:lineIdentity, value});
        order.push("metadata_header_" + headers.length + "_parsed");
      }
    }
    if (headers.length === 2) break;
    offset = end + 1;
    lineNumber += 1;
  }
  if (headers.length !== 2) throw new Error("Required two metadata headers were not found");
  const fixedSuffix = "/reproduction/actual196_candidate110_split21_41ada/persistent_prefix_register_0001/hosted_first_compile/execution_evidence/failure.json";
  const path = headers[1].value.path;
  if (!path.endsWith(fixedSuffix)) throw new Error("Second header lacks the fixed current source path");
  const workspace = path.slice(0, -fixedSuffix.length);
  if (workspace !== expected.required_fields.actual_provider_workspace) throw new Error("Actual workspace mismatch");
  return {
    schema:"p196.independent.persistent_prefix.two_header_observation.v1",
    status:"PASS_WHOLE_RAW_IDENTITY_THEN_TWO_CURRENT_METADATA_HEADERS",
    whole_raw_identity:whole,
    observation_order:order,
    selected_headers:headers,
    selected_header_count:2,
    maximum_headers:2,
    maximum_header_bytes_each:expected.required_fields.maximum_header_bytes_each,
    selected_header_bytes:headers.reduce((n,h)=>n+h.line_identity.bytes,0),
    actual_provider_workspace:workspace,
    whole_raw_identity_before_headers:true,
    kind_key_order_independent:true,
    json_parse_invocations:2,
    payload_chunks_parsed:0,
    remaining_headers_parsed:0,
    terminal_records_parsed:0,
    decoder_invocations:0,
    original_requests:0,
    archive_requests:0,
    stage_or_proof_outcome_inferred:false
  };
}
