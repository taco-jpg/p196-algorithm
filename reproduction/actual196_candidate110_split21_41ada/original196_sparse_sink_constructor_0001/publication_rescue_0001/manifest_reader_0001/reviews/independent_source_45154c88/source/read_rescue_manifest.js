function readOriginal196RescueManifest(raw, binding, identity, utf8Bytes) {
  "use strict";
  // Metadata only. The caller pins and hashes the complete saved UTF8 body first.
  // No body fetch, hash implementation, fixture, result parse, or filesystem operation.
  const MANIFEST_CAP = 4194304, PART_BYTES = 262144, TOTAL_CAP = 603979776;
  const RESCUED_CAP = 570425344, FILES_CAP = 1088, PARTS_CAP = 3392;
  const SCOPE = "original196-publication-rescue-0001";
  const REPOSITORY = "taco-jpg/p196-algorithm";
  const PREFIX = "reproduction/actual196_candidate110_split21_41ada/original196_sparse_sink_constructor_0001/publication_rescue_0001/recovery_results_0001";
  const ACTUAL_KEYS = ["candidate_sha","source_parent","run_id","job_id","attempt","event","branch","workflow_path","job_name"];
  const PIN_KEYS = ["bytes","sha256","git_blob"];
  const FILE_KEYS = ["path","bytes","sha256","computed_git_blob","git_blob","representation","parts","semantic_acceptance"];
  const PART_KEYS = ["ordinal","offset","bytes","sha256","git_blob","path"];
  const TOP_KEYS = ["schema","status","scope_id","binding","current_actual","failed_recovery_actual","construction_actual","rescue_artifact","copy_receipt","admission","admission_status","result_prefix","files","total_files","total_bytes","part_bytes","unique_parts","planned_blob_POSTs","source_inventory","manifest_frozen_before_any_publication_network","all_regular_rescue_files_included","whole_rescue_ZIP_included_as_opaque_file","previous_call_ledgers_retained_unchanged","previous_unknown_POST_outcomes_preserved","later_current_publication_ledger_location","multipart_whole_Git_is_computed_only","current_numeric_job_id_binding","subject_calls","original_artifact_requests","old_scopes_reentered","result_JSON_parsed","result_semantics_admitted","proof_acceptance","P196"];
  const AUTHORITY = {"source_commit":"6c4a0ffb998e82c86d8cd263a720acac3ba128b5","intake_source_commit":"9273c58df6ef032df1a6541cc78c9089dfe9afd2","intake_contract":{"bytes":12387,"git_blob":"4e4af4d7d0c1d0ac7f50010e1fdf31398a49c6da","sha256":"125a628c7b56a74421307f85bfe8c48ff93c94fe01aaa2e59befa8f26da99534"},"publisher":{"bytes":36985,"sha256":"a729136f250c6a7d32fd7dc3c6bf6dfbdc8a4fa287b315a90fcdab47ef6b44c6","git_blob":"4ea47957c743d2a139f333389f05035350fa5cba"},"caller":{"bytes":15829,"sha256":"8bc2080644e974742de4632196ca010ac54808fa04bfbb6c14930abe475720fb","git_blob":"bb0f3fa5ad48461cbac06541f8b7f796ac18716a"},"serializer":{"bytes":7949,"sha256":"6f9464dfed9793cdc98772ba259a7de023c6c1ffca90b8a104c1100be5461e1c","git_blob":"034be67d0df1d75051334d8c74e35a00e06737b0"},"rescue_plan":{"bytes":10872,"sha256":"34b33ae5f3600e6faa7b1010ad894ef174679f110a22ea57d346fd0381290e76","git_blob":"4f4a92a120ff93c71a646d7ee32819cfdbdb65c9"},"control_index":{"bytes":1877,"sha256":"96064d5f166899eaa039d969a500ea8aade3da2923cc11dfedd030a7f4ea25ea","git_blob":"a92c3efe2ca6d893aa17be88c025049d26c9595b"},"Root_execution_controls_commit":"e003dfe261d13b2632ad0b3002d45537211b31d2","Root_copy_publication_checkpoint":"b1d1964309baa2652462b358dc19164c1711e1fd","Root_inputs":{"bytes":2012,"git_blob":"7fdada4ad73c4a93016c78cea017c3a56ac0c386","sha256":"69e3e83004db1c20373890331933cb8358d1291616151f5cbfddee54e004445d"},"Root_copy_reservation":{"bytes":1919,"git_blob":"4d4ef296e6b67a11733c71cb7793ce7db58fae0e","sha256":"0e0220dbd3b095f54fb8e3022b02acc2c8a1c83955fb14bc0fca09f21e5d52f6"},"Root_publication_reservation":{"bytes":1731,"git_blob":"d402d7cd7d364686643eea4841489b206989b866","sha256":"3bdfb806c42a4c152c6824d31622a1afb3920b640f2ce2becd820e8af242127f"},"peer_source_review":{"bytes":19867,"git_blob":"f4f520c30022de05ea7f1a3c0e3ffcee87043cc6","sha256":"63000bfbbab1e0d9e51eb1a316757b011cbcc1528221a36e95777878f345108a"},"Root_source_adoption":{"bytes":111997,"git_blob":"7a91a5a8a9a51c1473aa0f9143d7d74f8da20eb9","sha256":"a4e6ed9a3ad68e4aec2724a49e44f46710673a68e6c73f56bc057c25577d07a9"}};
  const PRIOR = {"original_artifact":{"id":18069390520,"name":"p196-original196-sparse-sink-construction-0001-52339558976-1","bytes":4727758,"sha256":"0e7181c41b67f4f641480a0a8abe7858a7357cac9641e734b0c79a9c7c29dcfc"},"prior_inputs":{"bytes":1433,"sha256":"d3808aa813887d4ceabfb26d38afcdc15e4317cf095dd34acda0100ee3cd1261","git_blob":"c04de2cc52c83a7005509ba482d3ad168fd38769"},"prior_copy_reservation":{"bytes":1956,"sha256":"d4ce49034796b5f39179d36180b3acb0640ed044013f65abc6176b065154370b","git_blob":"458e12a25ac9f0efb0bd06d9f0de4f6ad0fea1be"},"prior_publication_reservation":{"bytes":1778,"sha256":"c9b07203bb771d64ae19d86efd54914399b386b832f7bd2825057164a2d9db62","git_blob":"0187ce4338bb1b395ec2c007750c469f26b24db8"},"prior_plan":{"bytes":7510,"sha256":"760ae93a4e2801ce38d5250c99a1259ec2ac471f37e5e7fca0afcf1138190edb","git_blob":"289850b72ef9a44181a5bb0348126a9bfb58e209"},"prior_control_index":{"bytes":1497,"sha256":"8dff0120b621b93336b2532f36e9b80cdc450fe34ffb269675e07f788aff258b","git_blob":"e54bde514f496690829ac1578eecba4721d61163"}};
  const FIXED = {"schema":"p196.original196.publication_rescue.parts_manifest.v1","status":"COMPLETE_LOCAL_BYTE_PLAN_PENDING_IMMUTABLE_PUBLICATION","scope_id":"original196-publication-rescue-0001","result_prefix":"reproduction/actual196_candidate110_split21_41ada/original196_sparse_sink_constructor_0001/publication_rescue_0001/recovery_results_0001","part_bytes":262144,"failed_recovery_actual":{"candidate_sha":"1373ae26eebb2d6d290f18fde1ed03d2a130755e","source_parent":"407525ba41087f3bafbfd0b686bdc409088a6c7d","run_id":52345560648,"job_id":161899623549,"attempt":1,"event":"push","branch":"research/41ada-original196-whole-result-recovery-0001","workflow_path":".github/workflows/research-41ada-original196-whole-result-recovery-0001.yml","job_name":"recover-whole-result"},"construction_actual":{"candidate_sha":"d73c9adf90e652aef38f9a7d6d8652e1d0003af7","source_parent":"bd28431809d0b4caf13dca9d82b361ba07f0fc81","run_id":52339558976,"job_id":161879082584,"attempt":1,"event":"push","branch":"research/41ada-original196-sparse-sink-construction-0001","workflow_path":".github/workflows/research-41ada-original196-sparse-sink-construction-0001.yml","job_name":"construct-original196"},"rescue_artifact":{"id":18070567678,"name":"p196-original196-whole-result-recovery-0001-52345560648-1","bytes":13189120,"sha256":"51dbff3c7e11499591670c349d3a4c7b966d8d2717a2a9cd9d8a10d27f72da51"},"manifest_frozen_before_any_publication_network":true,"all_regular_rescue_files_included":true,"whole_rescue_ZIP_included_as_opaque_file":true,"previous_call_ledgers_retained_unchanged":true,"previous_unknown_POST_outcomes_preserved":true,"later_current_publication_ledger_location":"Always-uploaded complete rescue directory","multipart_whole_Git_is_computed_only":true,"current_numeric_job_id_binding":"PENDING_ROOT_PROVIDER_METADATA","subject_calls":0,"original_artifact_requests":0,"old_scopes_reentered":false,"result_JSON_parsed":false,"result_semantics_admitted":false,"proof_acceptance":false,"P196":"UNRESOLVED"};
  const out = {
    schema: "p196.original196.publication_rescue.manifest_reader_receipt.v1",
    status: "REJECTED_RESCUE_MANIFEST_METADATA_CLOSED",
    scope_id: SCOPE, manifest_JSON_parses: 0, complete_input_identity_matched: false,
    ordered_files: null, unique_parts: null, declared_receipt_locators: null,
    expected_publication_entries: null, manifest_locator: null,
    metadata_only: true, raw_part_reads: 0, archive_calls: 0, original_calls: 0,
    observer_calls: 0, subject_calls: 0, ref_mutations: 0, retry_allowed: false,
    whole_files_verified: false, parts_tree_membership_verified: false,
    result_JSON_parsed: false, result_semantics_admitted: false,
    proof_acceptance: false, P196: "UNRESOLVED", error: null
  };
  const fail = code => { throw new Error("RESCUE_MANIFEST:" + code); };
  const need = (yes, code) => { if (!yes) fail(code); };
  const object = v => v !== null && typeof v === "object" && !Array.isArray(v) &&
    (Object.getPrototypeOf(v) === Object.prototype || Object.getPrototypeOf(v) === null);
  const integer = (v, min, max) => typeof v === "number" &&
    Number.isSafeInteger(v) && !Object.is(v, -0) && v >= min && v <= max;
  const hex40 = v => typeof v === "string" && /^[0-9a-f]{40}$/.test(v);
  const hex64 = v => typeof v === "string" && /^[0-9a-f]{64}$/.test(v);
  function keys(v, expected, code) {
    need(object(v), code);
    const got = Object.keys(v);
    need(got.length === expected.length && expected.every(k =>
      Object.prototype.hasOwnProperty.call(v, k)), code);
    for (const k of got) {
      const d = Object.getOwnPropertyDescriptor(v, k);
      need(d && Object.prototype.hasOwnProperty.call(d, "value"), code);
    }
  }
  function same(a, b, depth = 0) {
    if (a === b) return true;
    if (depth > 16 || a === null || b === null || typeof a !== typeof b) return false;
    if (Array.isArray(a) || Array.isArray(b)) return Array.isArray(a) &&
      Array.isArray(b) && a.length === b.length &&
      a.every((x, i) => same(x, b[i], depth + 1));
    if (!object(a) || !object(b)) return false;
    const ka = Object.keys(a), kb = Object.keys(b);
    return ka.length === kb.length && ka.every(k =>
      Object.prototype.hasOwnProperty.call(b, k) && same(a[k], b[k], depth + 1));
  }
  function pin(v, cap, code) {
    keys(v, PIN_KEYS, code);
    need(integer(v.bytes, 0, cap) && hex64(v.sha256) && hex40(v.git_blob), code);
  }
  function copyPin(v) { return {bytes:v.bytes, sha256:v.sha256, git_blob:v.git_blob}; }
  function utf8Length(s, cap, code) {
    need(typeof s === "string" && s.length <= cap, code);
    const b = utf8Bytes(s);
    need((Array.isArray(b) || b instanceof Uint8Array) &&
      integer(b.length, 0, cap), code);
    return b.length;
  }
  function scalarString(s, cap, code) {
    need(typeof s === "string" && s.length <= cap, code);
    for (let i = 0; i < s.length; i++) {
      const n = s.charCodeAt(i);
      if (n >= 0xd800 && n <= 0xdbff) {
        need(i + 1 < s.length, code);
        const m = s.charCodeAt(++i);
        need(m >= 0xdc00 && m <= 0xdfff, code);
      } else need(n < 0xdc00 || n > 0xdfff, code);
    }
  }
  function unicodeCompare(a, b) {
    let i = 0, j = 0;
    while (i < a.length && j < b.length) {
      const x = a.codePointAt(i), y = b.codePointAt(j);
      if (x !== y) return x < y ? -1 : 1;
      i += x > 0xffff ? 2 : 1; j += y > 0xffff ? 2 : 1;
    }
    return i === a.length ? (j === b.length ? 0 : -1) : 1;
  }
  function logicalPath(p) {
    scalarString(p, 4096, "PATH_UNICODE");
    need(p.length > 0 && !p.startsWith("/") && !/[\\:\u0000-\u001f\u007f]/.test(p) &&
      p.split("/").every(x => x !== "" && x !== "." && x !== "..") &&
      utf8Length(p, 4096, "PATH_UTF8") <= 4096, "CANONICAL_RELATIVE_PATH");
  }
  function structuralBound(s) {
    const stack = [];
    let quoted = false, escaped = false, token = 0, containers = 0, separators = 0;
    for (let i = 0; i < s.length; i++) {
      const c = s[i];
      if (quoted) {
        need(++token <= 32768, "RAW_STRING_BOUND");
        if (escaped) escaped = false;
        else if (c === "\\") escaped = true;
        else if (c === '"') quoted = false;
      } else if (c === '"') { quoted = true; token = 0; }
      else if (c === "{" || c === "[") {
        need(++containers <= 10000, "CONTAINER_BOUND");
        stack.push(c); need(stack.length <= 16, "DEPTH_BOUND");
      } else if (c === "}" || c === "]") {
        need(stack.length > 0 && stack.pop() === (c === "}" ? "{" : "["), "DELIMITERS");
      } else if (c === "," || c === ":") need(++separators <= 100000, "SEPARATOR_BOUND");
    }
    need(!quoted && !escaped && stack.length === 0, "COMPLETE_STRUCTURE");
  }
  // Exact cohort_common.encode: ensure_ascii=False, sort_keys=True, indent=2,
  // allow_nan=False, followed by one LF. Exact equality rejects duplicate keys,
  // including escaped aliases, after the single native parse.
  function producerCanonical(value, maximum) {
    const pieces = [];
    let length = 0, nodes = 0;
    function emit(s) {
      length += s.length;
      need(length <= maximum && pieces.length < 500000, "CANONICAL_OUTPUT_BOUND");
      pieces.push(s);
    }
    function quote(s) {
      scalarString(s, 32768, "STRING_SCALARS");
      const q = ['"'];
      for (let i = 0; i < s.length; i++) {
        const n = s.charCodeAt(i), c = s[i];
        if (c === '"') q.push('\\"');
        else if (c === "\\") q.push("\\\\");
        else if (n === 8) q.push("\\b");
        else if (n === 9) q.push("\\t");
        else if (n === 10) q.push("\\n");
        else if (n === 12) q.push("\\f");
        else if (n === 13) q.push("\\r");
        else if (n < 32) q.push("\\u" + n.toString(16).padStart(4, "0"));
        else if (n >= 0xd800 && n <= 0xdbff) q.push(s[i] + s[++i]);
        else q.push(c);
      }
      q.push('"'); return q.join("");
    }
    function walk(v, depth) {
      need(++nodes <= 100000 && depth <= 16, "CANONICAL_STRUCTURE_BOUND");
      if (v === null) { emit("null"); return; }
      if (typeof v === "boolean") { emit(v ? "true" : "false"); return; }
      if (typeof v === "number") {
        need(integer(v, 0, Number.MAX_SAFE_INTEGER), "SAFE_JSON_INTEGER");
        emit(String(v)); return;
      }
      if (typeof v === "string") { emit(quote(v)); return; }
      const pad = " ".repeat(2 * depth), next = pad + "  ";
      if (Array.isArray(v)) {
        need(v.length <= PARTS_CAP, "JSON_ARRAY_BOUND");
        if (!v.length) { emit("[]"); return; }
        emit("[\n");
        for (let i = 0; i < v.length; i++) {
          emit(next); walk(v[i], depth + 1); emit(i + 1 < v.length ? ",\n" : "\n");
        }
        emit(pad + "]"); return;
      }
      need(object(v), "JSON_VALUE_TYPE");
      const kk = Object.keys(v);
      need(kk.length <= 64, "JSON_OBJECT_KEYS_BOUND");
      for (const k of kk) scalarString(k, 32768, "JSON_KEY_SCALARS");
      kk.sort(unicodeCompare);
      if (!kk.length) { emit("{}"); return; }
      emit("{\n");
      for (let i = 0; i < kk.length; i++) {
        emit(next + quote(kk[i]) + ": "); walk(v[kk[i]], depth + 1);
        emit(i + 1 < kk.length ? ",\n" : "\n");
      }
      emit(pad + "}");
    }
    walk(value, 0); emit("\n"); return pieces.join("");
  }
  try {
    need(typeof utf8Bytes === "function", "PINNED_UTF8_ENCODER");
    keys(binding, ["schema","status","scope_id","source_only","repository","authority",
      "prior_authority","provider_actual","pointer","manifest","runtime_binding",
      "runtime_binding_derivation","evidence","prerequisites","entry"], "BINDING_FIELDS");
    need(binding.schema === "p196.original196.publication_rescue.manifest_binding.v1" &&
      binding.status === "ROOT_BOUND_SINGLE_RESCUE_MANIFEST_METADATA_READ" &&
      binding.scope_id === SCOPE && binding.source_only === false &&
      binding.repository === REPOSITORY, "CURRENT_BINDING_SCOPE");
    need(same(binding.authority, AUTHORITY) && same(binding.prior_authority, PRIOR),
      "FROZEN_SOURCE_AND_CONTROL_AUTHORITIES");
    keys(binding.entry, ["state","ordinal","maximum_invocations","retry_budget",
      "Root_reservation_commit","claim_commit","claim","claim_readback_pass"], "ENTRY_FIELDS");
    need(binding.entry.state === "ATTEMPTED_CLOSED_NO_RETRY" &&
      binding.entry.ordinal === 1 && binding.entry.maximum_invocations === 1 &&
      binding.entry.retry_budget === 0 && hex40(binding.entry.Root_reservation_commit) &&
      hex40(binding.entry.claim_commit) && binding.entry.claim_readback_pass === true,
      "DURABLE_CLOSED_ENTRY_REQUIRED");
    pin(binding.entry.claim, MANIFEST_CAP, "ENTRY_CLAIM_PIN");
    keys(binding.prerequisites, ["complete_saved_manifest_identity_verified",
      "accepted_pointer_receipt_verified","result_commit_parent_tree_verified",
      "source_and_controls_verified","runtime_binding_derived_without_manifest"], "PREREQUISITE_FIELDS");
    need(Object.values(binding.prerequisites).every(x => x === true), "EXTERNAL_PREREQUISITES");
    keys(binding.evidence, ["pointer_receipt","pointer_receipt_commit","pointer_status",
      "manifest_custody_commit","provider_run","provider_jobs",
      "result_commit","result_tree","result_parent"], "EVIDENCE_FIELDS");
    pin(binding.evidence.pointer_receipt, MANIFEST_CAP, "POINTER_RECEIPT_PIN");
    pin(binding.evidence.provider_run, MANIFEST_CAP, "PROVIDER_RUN_PIN");
    pin(binding.evidence.provider_jobs, MANIFEST_CAP, "PROVIDER_JOBS_PIN");
    need(hex40(binding.evidence.pointer_receipt_commit) &&
      hex40(binding.evidence.manifest_custody_commit) &&
      binding.evidence.pointer_status === "PASS_EXACT_SINGLE_POINTER_METADATA_ONLY",
      "EXACT_SAVED_METADATA_AUTHORITIES");
    keys(binding.provider_actual, ACTUAL_KEYS, "PROVIDER_ACTUAL_FIELDS");
    const actual = binding.provider_actual;
    need(hex40(actual.candidate_sha) && actual.source_parent === AUTHORITY.source_commit &&
      integer(actual.run_id, 1, Number.MAX_SAFE_INTEGER) &&
      integer(actual.job_id, 1, Number.MAX_SAFE_INTEGER) && actual.attempt === 1 &&
      actual.event === "push" &&
      actual.branch === "research/41ada-original196-publication-rescue-0001" &&
      actual.workflow_path === ".github/workflows/research-41ada-original196-publication-rescue-0001.yml" &&
      actual.job_name === "rescue-publication", "CURRENT_PROVIDER_TUPLE");
    need(actual.candidate_sha !== FIXED.failed_recovery_actual.candidate_sha &&
      actual.candidate_sha !== FIXED.construction_actual.candidate_sha &&
      actual.run_id !== FIXED.failed_recovery_actual.run_id &&
      actual.run_id !== FIXED.construction_actual.run_id, "DISTINCT_CURRENT_SCOPE");
    const runtime = {
      candidate_sha:actual.candidate_sha, source_parent:actual.source_parent,
      run_id:actual.run_id, job_id:null, attempt:1, event:"push", branch:actual.branch,
      workflow_path:actual.workflow_path, job_name:actual.job_name
    };
    pin(binding.runtime_binding, 1048576, "EXPECTED_RUNTIME_BINDING_PIN");
    need(binding.runtime_binding.bytes > 0 &&
      binding.runtime_binding_derivation === "EXACT_FROZEN_CALLER_C507_AND_PROVIDER_WITHOUT_MANIFEST",
      "INDEPENDENT_RUNTIME_BINDING_RECIPE");
    keys(binding.pointer, ["kind","status","commit","tree","parent","prefix","manifest",
      "calls","copy_calls","admission_status","subject_calls","result_semantics_admitted",
      "proof_acceptance"], "POINTER_FIELDS");
    const pointer = binding.pointer;
    need(pointer.kind === "ORIGINAL196_PUBLICATION_RESCUE_POINTER" &&
      pointer.status === "IMMUTABLE_RESCUE_CUSTODY_CREATED_READBACK_PENDING" &&
      hex40(pointer.commit) && hex40(pointer.tree) &&
      pointer.parent === actual.candidate_sha && pointer.prefix === PREFIX &&
      pointer.subject_calls === 0 && pointer.result_semantics_admitted === false &&
      pointer.proof_acceptance === false, "EXACT_POINTER_SCOPE");
    need(binding.evidence.result_commit === pointer.commit &&
      binding.evidence.result_tree === pointer.tree &&
      binding.evidence.result_parent === pointer.parent, "RESULT_PUBLICATION_BINDING");
    keys(pointer.calls, ["GET","blob","tree","commit"], "PUBLICATION_COUNTER_FIELDS");
    need(integer(pointer.calls.GET, 1, 16) && integer(pointer.calls.blob, 1, 3393) &&
      pointer.calls.tree === 1 && pointer.calls.commit === 1, "PUBLICATION_COUNTERS");
    keys(pointer.copy_calls, ["metadata_GET","archive_API_GET","signed_redirect_GET"], "COPY_COUNTER_FIELDS");
    need(Object.values(pointer.copy_calls).every(x => x === 1), "EXACT_RESCUE_COPY_COUNTERS");
    const dispositions = ["COMPLETE_PRIOR_COPY_VERIFIED_BYTES_ONLY","DIAGNOSTICS_ONLY_PRIOR_COPY_NOT_ADMITTED"];
    need(dispositions.includes(pointer.admission_status), "POINTER_BYTE_DISPOSITION");
    pin(binding.manifest, MANIFEST_CAP, "ROOT_MANIFEST_PIN");
    pin(pointer.manifest, MANIFEST_CAP, "POINTER_MANIFEST_PIN");
    pin(identity, MANIFEST_CAP, "EXTERNAL_WHOLE_IDENTITY");
    need(binding.manifest.bytes > 0 && same(pointer.manifest, binding.manifest) &&
      same(identity, binding.manifest), "WHOLE_IDENTITY_BEFORE_PARSE");
    need(typeof raw === "string" && raw.length <= MANIFEST_CAP &&
      utf8Length(raw, MANIFEST_CAP, "COMPLETE_RAW_UTF8_CAP") === identity.bytes,
      "COMPLETE_RAW_UTF8_LENGTH");
    out.complete_input_identity_matched = true;
    structuralBound(raw);
    out.manifest_JSON_parses = 1;
    const m = JSON.parse(raw);
    need(producerCanonical(m, raw.length) === raw, "EXACT_PYTHON_PRODUCER_SERIALIZATION");
    keys(m, TOP_KEYS, "EXACT_34_MANIFEST_FIELDS");
    for (const [k, v] of Object.entries(FIXED)) need(same(m[k], v), "FIXED_MANIFEST_" + k);
    keys(m.current_actual, ACTUAL_KEYS, "SAVED_RUNTIME_FIELDS");
    need(same(m.current_actual, runtime) && m.current_actual.job_id === null,
      "CURRENT_RUN_WITH_SAVED_NULL_JOB");
    pin(m.binding, 1048576, "DECLARED_RUNTIME_BINDING");
    need(same(m.binding, binding.runtime_binding), "INDEPENDENT_RUNTIME_BINDING_MATCH");
    pin(m.copy_receipt, 1048576, "DECLARED_COPY_RECEIPT");
    pin(m.admission, TOTAL_CAP, "DECLARED_ADMISSION");
    pin(m.source_inventory, TOTAL_CAP, "DECLARED_SOURCE_INVENTORY");
    need(m.admission_status === pointer.admission_status, "SAME_DECLARED_ADMISSION_STATUS");
    need(Array.isArray(m.files) && integer(m.files.length, 1, FILES_CAP), "COMPLETE_FILE_COUNT_BOUND");
    const byPath = new Map(), byPart = new Map(), byWhole = new Map();
    let total = 0, references = 0, rescuedFiles = 0, rescuedBytes = 0, generatedFiles = 0;
    let previous = null;
    for (const f of m.files) {
      keys(f, FILE_KEYS, "EXACT_FILE_FIELDS"); logicalPath(f.path);
      need(previous === null || unicodeCompare(previous, f.path) < 0, "STRICT_UNICODE_FILE_ORDER");
      previous = f.path;
      need(!byPath.has(f.path) && !f.path.startsWith("publication/"), "UNIQUE_PUBLICATION_EXCLUDED_PATH");
      need(!f.path.startsWith("current_publication/") ||
        f.path === "current_publication/prepare_claim.json" ||
        f.path === "current_publication/source_inventory.json", "EXACT_VIRTUAL_PUBLICATION_PATH");
      need(integer(f.bytes, 0, TOTAL_CAP) && hex64(f.sha256) &&
        hex40(f.computed_git_blob) && f.semantic_acceptance === false, "FILE_IDENTITY_AND_SCOPE");
      const count = Math.max(1, Math.ceil(f.bytes / PART_BYTES));
      need(count <= PARTS_CAP && Array.isArray(f.parts) && f.parts.length === count,
        "CANONICAL_PART_COUNT");
      let offset = 0;
      for (let i = 0; i < f.parts.length; i++) {
        const p = f.parts[i]; keys(p, PART_KEYS, "EXACT_PART_FIELDS");
        const expectedBytes = f.bytes === 0 ? 0 : Math.min(PART_BYTES, f.bytes - offset);
        need(p.ordinal === i + 1 && p.offset === offset &&
          integer(p.bytes, 0, PART_BYTES) && p.bytes === expectedBytes &&
          hex64(p.sha256) && hex40(p.git_blob) && p.path === "parts/" + p.git_blob + ".raw",
          "ORDERED_PART_DESCRIPTOR");
        need(f.bytes === 0 ? count === 1 && p.bytes === 0 : p.bytes > 0,
          "EMPTY_AND_NONEMPTY_PARTS");
        const prior = byPart.get(p.git_blob);
        if (prior) need(prior.bytes === p.bytes && prior.sha256 === p.sha256 &&
          prior.path === p.path, "REPEATED_PART_CONSISTENCY");
        else byPart.set(p.git_blob, {bytes:p.bytes, sha256:p.sha256, git_blob:p.git_blob, path:p.path});
        offset += p.bytes;
        need(++references <= PARTS_CAP, "TOTAL_PART_REFERENCE_BOUND");
      }
      need(offset === f.bytes, "COMPLETE_FILE_BYTE_SPAN");
      if (count === 1) {
        const p = f.parts[0];
        need(f.representation === "WHOLE_GIT_BLOB" && f.git_blob === f.computed_git_blob &&
          f.git_blob === p.git_blob && f.sha256 === p.sha256 && f.bytes === p.bytes,
          "EXACT_SINGLE_PART_WHOLE");
      } else need(f.representation === "ORDERED_GIT_PARTS" && f.git_blob === null,
        "MULTIPART_COMPUTED_WHOLE_NOT_LOCATOR");
      const old = byWhole.get(f.computed_git_blob);
      if (old) need(old.bytes === f.bytes && old.sha256 === f.sha256 &&
        same(old.parts, f.parts), "REPEATED_WHOLE_DESCRIPTOR_CONSISTENCY");
      else byWhole.set(f.computed_git_blob, f);
      byPath.set(f.path, f);
      total += f.bytes;
      need(total <= TOTAL_CAP, "TOTAL_RAW_BYTE_BOUND");
      if (f.path.startsWith("rescued/")) {
        rescuedFiles++; rescuedBytes += f.bytes;
        need(rescuedFiles <= 1024 && rescuedBytes <= RESCUED_CAP, "RESCUED_INVENTORY_BOUND");
      } else need(++generatedFiles <= 64, "GENERATED_INVENTORY_BOUND");
    }
    for (const path of byPath.keys()) {
      const components = path.split("/");
      for (let i = 1; i < components.length; i++)
        need(!byPath.has(components.slice(0, i).join("/")), "NO_FILE_DIRECTORY_ALIAS");
    }
    const required = ["actual_binding.raw.json","copy_claim.json","metadata_attempt.json",
      "artifact_metadata.raw.json","artifact_selector_frozen.json","archive_API_attempt.json",
      "signed_redirect_attempt.json","artifact.zip","archive_index.json","extracted_files.json",
      "prior_copy_admission.json","copy_receipt.json","current_publication/prepare_claim.json",
      "current_publication/source_inventory.json"];
    for (const path of required) need(byPath.has(path), "MISSING_KNOWN_PRODUCER_FILE");
    function joinPin(path, expected) {
      const f = byPath.get(path);
      need(f && f.bytes === expected.bytes && f.sha256 === expected.sha256 &&
        f.computed_git_blob === expected.git_blob, "LOGICAL_FILE_PIN_JOIN");
      return {logical_path:path, bytes:f.bytes, sha256:f.sha256,
        computed_git_blob:f.computed_git_blob, git_blob:f.git_blob,
        representation:f.representation, whole_bytes_verified:false};
    }
    const receiptLocators = {
      runtime_binding:joinPin("actual_binding.raw.json", binding.runtime_binding),
      copy_receipt:joinPin("copy_receipt.json", m.copy_receipt),
      admission:joinPin("prior_copy_admission.json", m.admission),
      source_inventory:joinPin("current_publication/source_inventory.json", m.source_inventory)
    };
    const zip = byPath.get("artifact.zip");
    need(zip.bytes === FIXED.rescue_artifact.bytes && zip.sha256 === FIXED.rescue_artifact.sha256,
      "INDEPENDENT_RESCUE_ZIP_IDENTITY");
    need(integer(m.total_files, 1, FILES_CAP) && m.total_files === m.files.length &&
      integer(m.total_bytes, 0, TOTAL_CAP) && m.total_bytes === total &&
      integer(m.unique_parts, 1, PARTS_CAP) && m.unique_parts === byPart.size &&
      integer(m.planned_blob_POSTs, 2, 3393) &&
      m.planned_blob_POSTs === byPart.size + 1 &&
      m.planned_blob_POSTs === pointer.calls.blob, "EXACT_TOTALS_AND_POINTER_BLOBS");
    const unique = [...byPart.values()].sort((a,b) =>
      a.git_blob < b.git_blob ? -1 : a.git_blob > b.git_blob ? 1 : 0).map(p => ({
        ...p, repository:REPOSITORY, ref:pointer.commit, immutable_path:PREFIX + "/" + p.path,
        bytes_verified:false, tree_membership_verified:false
      }));
    const files = m.files.map(f => ({
      logical_path:f.path, bytes:f.bytes, sha256:f.sha256, computed_git_blob:f.computed_git_blob,
      git_blob:f.git_blob, representation:f.representation,
      parts:f.parts.map(p => ({...p, repository:REPOSITORY, ref:pointer.commit,
        immutable_path:PREFIX + "/" + p.path})),
      whole_bytes_verified:false, semantic_acceptance:false
    }));
    const entries = unique.map(p => ({path:PREFIX + "/" + p.path, mode:"100644",
      type:"blob", git_blob:p.git_blob, bytes:p.bytes, sha256:p.sha256}));
    entries.push({path:PREFIX + "/recovery_manifest.json", mode:"100644",
      type:"blob", ...copyPin(binding.manifest)});
    out.status = "PASS_EXACT_RESCUE_MANIFEST_METADATA_ONLY";
    out.ordered_files = files; out.unique_parts = unique;
    out.declared_receipt_locators = receiptLocators;
    out.expected_publication_entries = entries;
    out.manifest_locator = {repository:REPOSITORY, ref:pointer.commit,
      path:PREFIX + "/recovery_manifest.json", ...copyPin(binding.manifest)};
    out.current_runtime_actual = runtime; out.current_numeric_provider_job_id = actual.job_id;
    out.saved_runtime_numeric_job_id = null; out.admission_status = m.admission_status;
    out.reported_disposition_is_not_byte_or_semantic_acceptance = true;
    out.total_files = files.length; out.total_bytes = total; out.unique_part_count = unique.length;
    out.total_part_references = references; out.rescued_files = rescuedFiles;
    out.rescued_bytes = rescuedBytes; out.generated_files = generatedFiles;
    out.manifest_serialization = "EXACT_FROZEN_PYTHON_ENSURE_ASCII_FALSE_SORT_KEYS_INDENT2_LF";
    out.duplicate_object_keys_rejected = true;
    out.durable_entry_claim = {commit:binding.entry.claim_commit, ...copyPin(binding.entry.claim)};
    return out;
  } catch (error) {
    out.status = "REJECTED_RESCUE_MANIFEST_METADATA_CLOSED";
    out.ordered_files = null; out.unique_parts = null; out.declared_receipt_locators = null;
    out.expected_publication_entries = null; out.manifest_locator = null;
    const message = error && typeof error.message === "string" ? error.message : "";
    out.error = message.startsWith("RESCUE_MANIFEST:") &&
      /^[A-Za-z0-9_]+$/.test(message.slice(16)) ? message.slice(16) : "BOUNDED_METADATA_PARSE_OR_VALIDATION_ERROR";
    return out;
  }
}
