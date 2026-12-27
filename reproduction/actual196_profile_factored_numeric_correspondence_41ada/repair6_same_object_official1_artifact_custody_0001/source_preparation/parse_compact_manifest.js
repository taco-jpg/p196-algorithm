/* Source-only compact custody manifest reader. Never reads members or invokes a subject. */
function parseFactoredRepair6SameObjectOfficial1ArtifactCustodyManifest(rawLog, binding, contractRaw, selectionRaw, identifyUtf8) {
  "use strict";
  const fail = message => { throw new Error(message); };
  const need = (value, message) => { if (!value) fail(message); };
  const integer = (v, minimum = 0) => Number.isSafeInteger(v) && v >= minimum;
  const hex40 = v => typeof v === "string" && /^[0-9a-f]{40}$/.test(v);
  const hex64 = v => typeof v === "string" && /^[0-9a-f]{64}$/.test(v);
  const samePin = (a, b) => a && b && ["bytes", "sha256", "git_blob"].every(k => a[k] === b[k]);
  function utf8Size(s) {
    need(typeof s === "string", "Exact UTF8 strings required");
    let size = 0;
    for (let i = 0; i < s.length; i++) {
      const x = s.charCodeAt(i);
      if (x < 128) size++;
      else if (x < 2048) size += 2;
      else if (x >= 0xd800 && x <= 0xdbff) {
        need(i + 1 < s.length && s.charCodeAt(i + 1) >= 0xdc00 && s.charCodeAt(i + 1) <= 0xdfff,
             "Unpaired high surrogate");
        i++; size += 4;
      } else {
        need(!(x >= 0xdc00 && x <= 0xdfff), "Unpaired low surrogate");
        size += 3;
      }
    }
    return size;
  }
  function strictJson(text) {
    let p = 0, nodes = 0;
    const space = () => { while (p < text.length && /[ \t\r\n]/.test(text[p])) p++; };
    function string() {
      const start = p++;
      while (p < text.length) {
        const c = text[p++];
        if (c === '"') return JSON.parse(text.slice(start, p));
        if (c === "\\") {
          need(p < text.length, "Truncated escape");
          const e = text[p++];
          if (e === "u") {
            need(/^[0-9a-fA-F]{4}$/.test(text.slice(p, p + 4)), "Invalid unicode escape");
            p += 4;
          } else need('"\\/bfnrt'.includes(e), "Invalid string escape");
        } else need(c.charCodeAt(0) >= 32, "Unescaped control");
      }
      fail("Unterminated JSON string");
    }
    function value(depth) {
      space(); need(++nodes <= 100000 && depth <= 64, "JSON structural bound");
      const c = text[p];
      if (c === '"') return string();
      if (c === "{") {
        p++; space();
        const result = Object.create(null), keys = new Set();
        if (text[p] === "}") { p++; return result; }
        while (true) {
          need(text[p] === '"', "Object key expected");
          const key = string();
          need(!keys.has(key), "Duplicate JSON key");
          keys.add(key); space(); need(text[p++] === ":", "Colon expected");
          result[key] = value(depth + 1); space();
          const close = text[p++];
          if (close === "}") return result;
          need(close === ",", "Object comma expected"); space();
        }
      }
      if (c === "[") {
        p++; space(); const result = [];
        if (text[p] === "]") { p++; return result; }
        while (true) {
          result.push(value(depth + 1)); space(); const close = text[p++];
          if (close === "]") return result;
          need(close === ",", "Array comma expected");
        }
      }
      for (const [word, item] of [["true", true], ["false", false], ["null", null]]) {
        if (text.slice(p, p + word.length) === word) { p += word.length; return item; }
      }
      const match = /^-?(0|[1-9][0-9]*)/.exec(text.slice(p));
      need(match && match[0] !== "-0" && match[0].replace("-", "").length <= 16, "Integer JSON token required");
      p += match[0].length; const n = Number(match[0]);
      need(Number.isSafeInteger(n), "Lossless JSON integer required");
      return n;
    }
    const result = value(0); space(); need(p === text.length, "Trailing JSON bytes");
    return result;
  }
  function canonical(v) {
    if (Array.isArray(v)) return "[" + v.map(canonical).join(",") + "]";
    if (v !== null && typeof v === "object")
      return "{" + Object.keys(v).sort().map(k => JSON.stringify(k) + ":" + canonical(v[k])).join(",") + "}";
    return JSON.stringify(v);
  }
  need(typeof identifyUtf8 === "function", "Reviewed identity callback required");
  const wholeBytes = utf8Size(rawLog);
  need(wholeBytes <= 8388608, "Whole recovery stdout exceeds 8 MiB");
  const whole = identifyUtf8(rawLog);
  need(whole.bytes === wholeBytes && samePin(whole, binding.raw_log), "Whole original recovery stdout identity mismatch");
  /* No JSON token, including metadata, is parsed before the whole retained stdout hash above. */
  const cp = identifyUtf8(contractRaw), sp = identifyUtf8(selectionRaw);
  need(samePin(cp, binding.contract) && samePin(sp, binding.selection), "Exact reviewed format sources required");
  const contract = strictJson(contractRaw), selection = strictJson(selectionRaw);
  need(contract.schema === "p196.factored6.same_object_official1.first_artifact_custody.v1" &&
       contract.artifact.id === 17966187332 && contract.artifact.size_in_bytes === 947476171 &&
       contract.artifact.digest === "sha256:b785be849ee926b5fc4f4d6d779afb0b1fb59d9e5474ce993fee49f2496a82b2",
       "Exact artifact scope required");
  need(hex40(binding.recovery_source_commit) && hex40(binding.reviewed_source_commit) &&
       integer(binding.recovery_run_id, 1) && integer(binding.recovery_job_id, 1) &&
       binding.recovery_attempt === 1 && binding.original_log_scope_closed === true &&
       binding.old_original_log_requests === 1 && binding.old_original_log_decoder_invocations === 0,
       "Actual recovery binding required");
  need(selection.member_count === 43 && selection.rows.length === 43 &&
       samePin(contract.selection, sp), "Frozen ordered current-member list");
  const marker = '"kind":"FACTORED6_SAME_OBJECT_OFFICIAL1_ARTIFACT_CUSTODY_MANIFEST"';
  const timestamp = /^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}(?:\.[0-9]{1,9})?Z /;
  let candidate = null, lineNumber = 0, foundLine = null;
  for (const originalLine of rawLog.split("\n")) {
    lineNumber++;
    const line = originalLine.endsWith("\r") ? originalLine.slice(0, -1) : originalLine;
    if (!line.includes(marker)) continue;
    const match = timestamp.exec(line);
    need(match !== null, "Manifest must be an actual timestamped stdout line");
    const payload = line.slice(match[0].length);
    need(payload.startsWith("{") && payload.endsWith("}") &&
         utf8Size(payload + "\n") <= contract.bounds.compact_manifest_bytes, "Compact manifest framing");
    need(candidate === null, "Duplicate compact custody manifest");
    candidate = payload; foundLine = lineNumber;
  }
  need(candidate !== null, "No compact custody manifest");
  const m = strictJson(candidate);
  need(m.schema === "p196.factored6.same_object_official1_artifact_custody.execution.v1" &&
       m.kind === "FACTORED6_SAME_OBJECT_OFFICIAL1_ARTIFACT_CUSTODY_MANIFEST", "Manifest protocol");
  need(["CUSTODY_ONLY_SELECTED_RAW_BLOBS_PUBLISHED", "INCOMPLETE_CUSTODY_REQUIRES_REVIEW"].includes(m.status),
       "Known custody status");
  need(canonical(m.original) === canonical(contract.original) &&
       canonical(m.artifact) === canonical(contract.artifact) &&
       canonical(m.old_log_scope) === canonical(contract.closed_log_scope), "Original metadata scope unchanged");
  const actual = m.recovery_actual;
  const incomplete = m.status === "INCOMPLETE_CUSTODY_REQUIRES_REVIEW";
  need(actual.source_commit === binding.recovery_source_commit && actual.run_id === binding.recovery_run_id &&
       (actual.job_id === binding.recovery_job_id || (incomplete && actual.job_id === null)) && actual.attempt === 1 &&
       (m.reviewed_source_commit === binding.reviewed_source_commit ||
        (incomplete && m.reviewed_source_commit === null)) &&
       (m.source_manifest_sha256 === binding.source_manifest_sha256 ||
        (incomplete && m.source_manifest_sha256 === null)), "Current recovery tuple");
  need(samePin(m.contract, cp) && samePin(m.selection, sp), "Manifest source identities");
  const counts = m.counters;
  for (const key of ["original_job_log_requests", "old_stdout_decoder_invocations", "subject_calls",
                    "compiler_calls", "kernel_calls", "solver_calls", "ref_writes", "tree_writes", "commit_writes"])
    need(counts[key] === 0, "Forbidden call: " + key);
  for (const key of ["archive_endpoint_requests", "archive_body_requests", "archive_directory_inspections"])
    need(integer(counts[key]) && counts[key] <= 1, "Single-use bound: " + key);
  need(integer(counts.selected_member_open_calls) && counts.selected_member_open_calls <= 43 &&
       integer(counts.metadata_requests) && counts.metadata_requests <= contract.bounds.metadata_request_limit &&
       integer(counts.blob_posts) && counts.blob_posts <= 43 &&
       integer(counts.blob_readbacks) && counts.blob_readbacks <= 43, "Request and member bounds");
  need(Array.isArray(m.member_records) && m.member_records.length <= 43, "Member record count");
  const seenBlobs = new Map(); let bytes = 0, present = 0, absent = 0;
  const allowed = ["NOT_READ", "MEMBER_READ_RESERVED", "RAW_SELECTED_STAGED",
                   "PRESENT_RAW_BLOB_EXACT", "ABSENT_EXACT_MEMBER"];
  for (let i = 0; i < m.member_records.length; i++) {
    const r = m.member_records[i], expected = selection.rows[i];
    need(r.role === expected.role && r.member === expected.member && r.required === expected.required &&
         allowed.includes(r.status), "Exact ordered member record");
    if (r.status === "ABSENT_EXACT_MEMBER") {
      need(expected.required === false && r.identity === null && r.publication === null, "Honest absent member");
      absent++; continue;
    }
    if (r.identity !== null) {
      const p = r.identity;
      need(integer(p.bytes) && p.bytes <= contract.bounds.selected_member_bytes &&
           hex40(p.git_blob) && hex64(p.sha256), "Member identity and bound");
      if (expected.expected !== null) need(samePin(p, expected.expected), "Pinned current source member");
      if (seenBlobs.has(p.git_blob)) need(samePin(seenBlobs.get(p.git_blob), p), "Shared blob identity consistency");
      seenBlobs.set(p.git_blob, p); bytes += p.bytes;
    }
    if (r.status === "PRESENT_RAW_BLOB_EXACT") {
      need(r.identity !== null && ["IMMUTABLE_BLOB_CREATED_AND_EXACT_READBACK",
           "REUSED_EXACT_BLOB_FROM_THIS_EXECUTION"].includes(r.publication), "Exact raw publication record");
      present++;
    } else need(m.status === "INCOMPLETE_CUSTODY_REQUIRES_REVIEW", "Partial trace cannot be complete");
  }
  need(bytes <= contract.bounds.selected_total_bytes, "Selected total bound");
  need(m.whole_original_archive_in_Git === false && m.semantic_review === "NOT_PERFORMED" &&
       m.actual_compiler_status === null && m.actual_target_object_acceptance === null &&
       m.full_kernel_acceptance === false && m.P196 === "UNRESOLVED", "No proof or whole-archive-Git inference");
  const success = m.status === "CUSTODY_ONLY_SELECTED_RAW_BLOBS_PUBLISHED";
  if (success) {
    need(m.acquisition_complete === true && m.held_copy_verified === true &&
         m.selection_complete === true && m.publication_complete === true && m.failure === null &&
         m.member_records.length === 43 && present + absent === 43 &&
         counts.archive_endpoint_requests === 1 && counts.archive_body_requests === 1 &&
         counts.archive_directory_inspections === 1 && counts.selected_member_open_calls === present &&
         counts.blob_posts === seenBlobs.size && counts.blob_readbacks === counts.blob_posts &&
         m.selected_raw_total_bytes === bytes, "Complete custody counters");
    const held = m.held_artifact, wr = held && held.workflow_run;
    need(held && integer(held.id, 1) && held.id !== contract.artifact.id &&
         held.expired === false && typeof held.digest === "string" &&
         /^sha256:[0-9a-f]{64}$/.test(held.digest) &&
         held.name === contract.held_copy.name_prefix + "-" + actual.run_id + "-1" &&
         integer(held.size_in_bytes) && held.size_in_bytes >= 947476171 &&
         held.size_in_bytes <= 947476171 + contract.bounds.held_container_overhead_bytes &&
         wr.id === actual.run_id && wr.head_sha === actual.source_commit &&
         wr.repository_id === contract.repository_id && wr.head_repository_id === contract.repository_id &&
         wr.head_branch === contract.branch && m.held_original_member === "original_artifact.zip",
         "Durable distinct held-container binding");
  }
  const exactRaw = candidate + "\n";
  return {status: success ? "PARSED_CUSTODY_ONLY_MEMBER_IDENTITIES" : "PARSED_INCOMPLETE_CUSTODY_ONLY",
          raw_stdout_identity: whole, compact_manifest_identity: identifyUtf8(exactRaw),
          compact_manifest_raw: exactRaw, manifest_line: foundLine, manifest: m,
          raw_member_bodies_returned: 0, member_payload_parses: 0, old_decoder_calls: 0,
          full_kernel_acceptance: false, requires_independent_raw_blob_and_semantic_review: true};
}
