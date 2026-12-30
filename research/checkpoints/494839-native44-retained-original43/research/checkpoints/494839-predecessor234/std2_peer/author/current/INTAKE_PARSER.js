function retainedLogIntakeV1(H) {
  const protocols = {
    std_two: {prefix: "P196_STD_TWO", schema: "p196-std-two-retained-text-parts-v1"},
    incoming_trap_four: {prefix: "P196_INCOMING_TRAP_FOUR", schema: "p196-incoming-trap-four-retained-text-parts-v1"},
    column_normalization: {prefix: "P196_COLUMN_NORMALIZATION", schema: "p196-column-normalization-retained-text-parts-v1"},
    remaining97_finite36: {prefix: "P196_REMAINING97_FINITE36", schema: "p196-remaining97-finite36-retained-text-parts-v1"},
    remaining97_core_two: {prefix: "P196_REMAINING97_CORE_TWO", schema: "p196-remaining97-core-two-retained-text-parts-v1"},
    phase53_actual_guards_four: {prefix: "P196_PHASE53_ACTUAL_GUARDS_FOUR", schema: "p196-phase53-actual-guards-four-retained-text-parts-v1"},
    phase53_actual_guards_two: {prefix: "P196_PHASE53_ACTUAL_GUARDS_TWO", schema: "p196-phase53-actual-guards-two-retained-text-parts-v1"},
    head25_thirteen_cover: {prefix: "P196_HEAD25_THIRTEEN_COVER_TWO", schema: "p196-head25-thirteen-cover-two-retained-text-parts-v1"},
    fresh18_eleven: {prefix: "P196_FRESH18_ELEVEN", schema: "p196-fresh18-eleven-retained-text-parts-v1"},
    forward_official: {prefix: "P196_ACTUAL_PREFIX_FORWARD_OFFICIAL", schema: "p196-actual-prefix-forward-official-retained-text-parts-v1"},
    late_prefix_transport: {prefix: "P196_LATE_PREFIX_TRANSPORT", schema: "p196-late-prefix-transport-retained-text-parts-v1"},
    head25_through27: {prefix: "P196_FRESH_HEAD25_THROUGH27", schema: "p196-fresh-head25-through27-retained-text-parts-v1"},
    code1_head_core: {prefix: "P196_CODE1_HEAD_CORE", schema: "p196-code1-head-core-retained-text-parts-v1"},
    through36_remaining19: {prefix: "P196_THROUGH36_REMAINING19", schema: "p196-through36-remaining19-retained-text-parts-v1"},
    through36_light: {prefix: "P196_THROUGH36_LIGHT", schema: "p196-through36-light-retained-text-parts-v1"},
    native47: {prefix: "P196_NATIVE65_REMAINING47", schema: "p196-native65-remaining47-retained-text-parts-v1"},
    forest7: {prefix: "P196_GENERIC_FOREST_SEVEN", schema: "p196-generic-forest-seven-retained-text-parts-v1"},
    partial_projection: {prefix: "P196_PARTIAL_PREFIX_PROJECTION", schema: "p196-partial-prefix-projection-retained-text-parts-v1"},
    saved_path_kernel: {prefix: "P196_SAVED_PATH_KERNEL", schema: "p196-saved-path-kernel-retained-text-parts-v1"},
    native65: {prefix: "P196_TERMINAL5365", schema: "p196-terminal53-65-retained-text-parts-v1"},
    native195: {prefix: "P196_FIVE_ROOTS_NEXT_COLUMN", schema: "p196-five-roots-next-column-retained-text-parts-v1"},
    native7: {prefix: "P196_CLOCK_BOUNDARY7", schema: "p196-clock-boundary-seven-retained-text-parts-v1"},
    std2: {prefix: "P196_CLOCK_ZERO_STD", schema: "p196-clock-zero-std-retained-text-parts-v1"},
    native103: {prefix: "P196_THIRTEEN103", schema: "p196-thirteen-103-retained-text-parts-v1"},
    native3: {prefix: "P196_SELECTED13_GLOBAL96", schema: "p196-selected13-global96-retained-text-parts-v1"},
    native218: {prefix: "P196_Z4579_PHASE27", schema: "p196-z4579-phase27-retained-text-parts-v1"},
    native21: {prefix: "P196_Z3_WIDTH14", schema: "p196-z3-width14-retained-text-parts-v1"},
    z8one: {prefix: "P196_Z8_REMAINING_ONE", schema: "p196-z8-remaining-one-retained-text-parts-v1"}
  };
  function require(value, message) { if (!value) throw Error(message); }
  function stable(value) {
    if (Array.isArray(value)) return "[" + value.map(stable).join(",") + "]";
    if (value && typeof value === "object") return "{" + Object.keys(value).sort().map(k => JSON.stringify(k) + ":" + stable(value[k])).join(",") + "}";
    return JSON.stringify(value);
  }
  function same(a, b) { return stable(a) === stable(b); }
  function pinEqual(actual, expected) {
    require(expected && Number.isSafeInteger(expected.bytes) && expected.bytes >= 0, "pin byte count");
    require(/^[a-f0-9]{40}$/.test(expected.git_blob) && /^[a-f0-9]{64}$/.test(expected.sha256), "pin hashes");
    require(actual.bytes === expected.bytes && actual.git_blob === expected.git_blob && actual.sha256 === expected.sha256, "complete byte pin mismatch");
  }
  function encodedJSON(log, marker, maxEncoded) {
    const text = log.slice(marker.body_start, marker.body_end);
    require(text.length <= maxEncoded && text.length % 4 === 0 && /^[A-Za-z0-9+/]*={0,2}$/.test(text), "bounded canonical record encoding");
    const bytes = H.decode(text), raw = H.textOf(bytes);
    return {raw, pin: H.pinBytes(bytes), value: JSON.parse(raw)};
  }
  function scan(log, family) {
    const protocol = protocols[family]; require(protocol, "unknown protocol");
    const prefix = protocol.prefix + "_", found = [];
    let cursor = 0;
    while (true) {
      const at = log.indexOf(prefix, cursor); if (at < 0) break;
      const lineStart = log.lastIndexOf("\n", at - 1) + 1;
      const before = log.slice(lineStart, at);
      let end = log.indexOf("\n", at); if (end < 0) end = log.length;
      cursor = end + 1;
      if (before !== "" && !/^(?:\uFEFF)?\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z[ \t]+$/.test(before)) continue;
      if (end > at && log[end - 1] === "\r") end--;
      const suffixes = [["RESULT", "SOURCE_RESULT_BASE64="], ["BEGIN", "RETAINED_BEGIN_BASE64="], ["PART", "RETAINED_PART_BASE64="], ["END", "RETAINED_END_BASE64="]];
      const pair = suffixes.find(x => log.startsWith(prefix + x[1], at));
      require(pair, "unexpected protocol marker");
      found.push({type: pair[0], offset: at, body_start: at + prefix.length + pair[1].length, body_end: end});
    }
    return {family, protocol, markers: found};
  }
  function finalResult(log, index) {
    const records = index.markers.filter(m => m.type === "RESULT");
    require(records.length === 1, "exactly one complete final result required");
    return encodedJSON(log, records[0], 2 * 1024 * 1024);
  }
  function groups(log, index, result) {
    require(result && Array.isArray(result.subjects), "final subject records");
    const expected = new Map(), artifactOnly = [];
    for (const row of result.subjects) for (const item of row.retained_log_copies || []) {
      require(item.module === row.module && ["stdout", "stderr", "original_object_envelope"].includes(item.kind), "retained descriptor ownership");
      if (item.log_emitted === false) {
        require(item.status === "COMPLETE_FILE_RETAINED_IN_ARTIFACT_ONLY", "artifact-only status");
        artifactOnly.push(item); continue;
      }
      require(item.log_emitted === true && item.status === "EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE", "complete descriptor status");
      const key = item.module + "\0" + item.kind;
      require(!expected.has(key), "duplicate expected descriptor"); expected.set(key, item);
    }
    const records = index.markers.filter(m => m.type !== "RESULT"), output = [], seen = new Set();
    const finals = index.markers.filter(m => m.type === "RESULT");
    require(finals.length === 1 && (records.length === 0 || finals[0].offset > records[records.length - 1].offset), "final result follows retained copies");
    let i = 0;
    while (i < records.length) {
      const begin = records[i++]; require(begin.type === "BEGIN", "record begins with header");
      const header = encodedJSON(log, begin, 65536).value;
      require(same(Object.keys(header).sort(), ["kind", "module", "part_byte_limit", "parts", "schema", "whole"]), "header exact fields");
      require(header.schema === index.protocol.schema && /^[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)+$/.test(header.module), "header schema/module");
      require(["stdout", "stderr", "original_object_envelope"].includes(header.kind), "header kind");
      pinEqual(header.whole, header.whole);
      const limit = header.kind === "original_object_envelope" ? 8 * 1024 * 1024 : 2 * 1024 * 1024;
      require(header.whole.bytes <= limit && header.part_byte_limit === 262144, "fixed retained bounds");
      require(header.parts === Math.max(1, Math.ceil(header.whole.bytes / 262144)), "exact part count");
      const key = header.module + "\0" + header.kind;
      require(expected.has(key) && !seen.has(key), "known unique retained group"); seen.add(key);
      const parts = [];
      for (let n = 0; n < header.parts; n++) {
        require(i < records.length && records[i].type === "PART", "complete ordered parts");
        parts.push(records[i++]);
      }
      require(i < records.length && records[i].type === "END", "complete end marker");
      const end = records[i++], complete = encodedJSON(log, end, 65536).value;
      require(same(complete, expected.get(key)), "original result/end descriptor equality");
      const projected = Object.fromEntries(["schema", "kind", "module", "whole", "parts", "part_byte_limit"].map(k => [k, complete[k]]));
      require(same(projected, header) && Array.isArray(complete.part_pins) && complete.part_pins.length === header.parts, "header/end equality");
      output.push({key, header, begin, parts, end, complete});
    }
    require(seen.size === expected.size, "all declared log copies present");
    return {groups: output, artifact_only: artifactOnly};
  }
  function materialize(log, group) {
    const header = group.header, data = new Uint8Array(header.whole.bytes), observed = [];
    let cursor = 0;
    for (let n = 0; n < group.parts.length; n++) {
      const part = encodedJSON(log, group.parts[n], 786432).value;
      require(same(Object.keys(part).sort(), ["content_base64", "kind", "module", "part", "part_byte_limit", "parts", "schema", "whole"]), "part exact fields");
      const projected = Object.fromEntries(["schema", "kind", "module", "whole", "parts", "part_byte_limit"].map(k => [k, part[k]]));
      require(same(projected, header), "part header equality");
      require(part.part && part.part.index === n && same(part.part, group.complete.part_pins[n]), "original ordered part pin");
      require(typeof part.content_base64 === "string" && part.content_base64.length <= 349528 && /^[A-Za-z0-9+/]*={0,2}$/.test(part.content_base64), "bounded part content");
      const bytes = H.decode(part.content_base64), pin = H.pinBytes(bytes);
      require(bytes.length === Math.min(262144, header.whole.bytes - cursor), "exact chunk length");
      pinEqual(pin, part.part);
      require(cursor + bytes.length <= data.length, "whole allocation bound");
      data.set(bytes, cursor); cursor += bytes.length; observed.push({index: n, ...pin});
    }
    require(cursor === data.length, "whole retained length");
    const pin = H.pinBytes(data); pinEqual(pin, header.whole);
    return {bytes: data, pin, part_pins: observed, kind: header.kind, module: header.module};
  }
  return {protocols, scan, finalResult, groups, materialize, stable, pinEqual};
}