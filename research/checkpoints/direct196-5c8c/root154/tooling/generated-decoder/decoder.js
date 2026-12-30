/* Pure V8 decoder for maintenance d7e40b3aa4db9e64d55578f80163026edb559334.
 * Dependencies (unchanged):
 * - checksum helper 7d7b238906d71611d127b26f82e32e94647fed9b;
 * - pako 2.1.0, nodeca/pako commit 3c06216518c259b569a5168dee867e6dabbe5160,
 *   dist/pako_inflate.min.js, SHA256
 *   fa226c8e1e3556993260e6a5c1fe94e225da59b3418a06811fdc51d308f8bb43.
 * Pako authors Vitaly Puzrin / Andrei Tuputcyn; MIT and Zlib licenses.
 * This adapter is new. No filesystem, network, native execution or patch application.
 */
function makeTerminalGeneratedDecoder(H, pako) {
  "use strict";
  const need = (x, m) => { if (!x) throw new Error("TERMINAL_GENERATED: " + m); };
  need(H && ["utf8", "sha256", "sha1", "pin"].every(k => typeof H[k] === "function"),
       "checksum helper interface");
  need(pako && typeof pako.Inflate === "function", "pako Inflate interface");
  const MiB = 1024 * 1024, CHUNK = 32768;
  const B64 = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const table = new Int16Array(128); table.fill(-1);
  for (let i = 0; i < 64; i++) table[B64.charCodeAt(i)] = i;
  const plain = x => x !== null && typeof x === "object" && !Array.isArray(x);
  const exactKeys = (x, keys, label) => {
    need(plain(x), label + " object");
    const got = Object.keys(x).sort(), wanted = keys.slice().sort();
    need(got.length === wanted.length && got.every((k, i) => k === wanted[i]),
         label + " fields");
  };
  const nat = (x, cap, label) => {
    need(Number.isSafeInteger(x) && x >= 0 && x <= cap, label + " bounded natural");
    return x;
  };
  const ascii = s => {
    need(typeof s === "string", "ASCII string");
    const b = new Uint8Array(s.length);
    for (let i = 0; i < s.length; i++) {
      const c = s.charCodeAt(i); need(c < 128, "non-ASCII byte"); b[i] = c;
    }
    return b;
  };
  function asciiText(bytes) {
    const chunks = [];
    for (let i = 0; i < bytes.length; i += 16384) {
      const part = bytes.subarray(i, Math.min(i + 16384, bytes.length));
      for (let j = 0; j < part.length; j++) need(part[j] < 128, "non-ASCII producer JSON");
      chunks.push(String.fromCharCode.apply(null, part));
    }
    return chunks.join("");
  }
  function identity(bytes) {
    need(bytes instanceof Uint8Array, "identity byte array");
    const prefix = ascii("blob " + bytes.length + "\0");
    const git = new Uint8Array(prefix.length + bytes.length);
    git.set(prefix); git.set(bytes, prefix.length);
    return {bytes: bytes.length, sha256: H.sha256(bytes), git_blob: H.sha1(git)};
  }
  function pinShape(p, cap, label) {
    exactKeys(p, ["bytes", "sha256", "git_blob"], label);
    nat(p.bytes, cap, label + " bytes");
    need(typeof p.sha256 === "string" && /^[0-9a-f]{64}$/.test(p.sha256),
         label + " SHA256");
    need(typeof p.git_blob === "string" && /^[0-9a-f]{40}$/.test(p.git_blob),
         label + " Git blob");
  }
  function equalPin(a, b, label) {
    need(a.bytes === b.bytes && a.sha256 === b.sha256 && a.git_blob === b.git_blob,
         label + " identity mismatch");
  }
  function fromBase64(s, expectedBytes) {
    need(typeof s === "string" && s.length % 4 === 0, "base64 length");
    const pad = s.endsWith("==") ? 2 : s.endsWith("=") ? 1 : 0;
    const size = s.length / 4 * 3 - pad;
    need(size === expectedBytes && s.length === 4 * Math.ceil(size / 3),
         "base64 declared byte count");
    const out = new Uint8Array(size); let j = 0;
    for (let i = 0; i < s.length; i += 4) {
      const values = [];
      for (let k = 0; k < 4; k++) {
        const c = s.charCodeAt(i + k);
        if (c === 61) {
          need(i + k >= s.length - pad && k >= 2, "base64 padding position");
          values.push(0);
        } else {
          need(c < 128 && table[c] >= 0 && i + k < s.length - pad,
               "base64 alphabet");
          values.push(table[c]);
        }
      }
      const [a, b, c, d] = values;
      if (i + 4 === s.length) {
        need(pad !== 2 || (b & 15) === 0, "base64 two-padding bits");
        need(pad !== 1 || (c & 3) === 0, "base64 one-padding bits");
      }
      if (j < size) out[j++] = (a << 2) | (b >> 4);
      if (j < size) out[j++] = ((b & 15) << 4) | (c >> 2);
      if (j < size) out[j++] = ((c & 3) << 6) | d;
    }
    need(j === size, "base64 decoded length");
    return out;
  }
  /* JSON.parse alone silently accepts duplicate keys. This scanner rejects them,
     including escaped aliases, before constructing null-prototype objects. */
  function uniqueJSON(text, label) {
    need(typeof text === "string", label + " JSON text");
    let i = 0, nodes = 0;
    const ws = () => { while (i < text.length && /[\x20\t\r\n]/.test(text[i])) i++; };
    function string() {
      need(text[i] === '"', label + " JSON string");
      const start = i++;
      while (i < text.length) {
        const c = text.charCodeAt(i++);
        if (c === 34) return JSON.parse(text.slice(start, i));
        need(c >= 32, label + " JSON control byte");
        if (c === 92) {
          need(i < text.length, label + " JSON escape");
          const e = text[i++];
          if (e === "u") {
            need(/^[0-9a-fA-F]{4}$/.test(text.slice(i, i + 4)), label + " Unicode escape");
            i += 4;
          } else need('"\\/bfnrt'.includes(e), label + " JSON escape kind");
        }
      }
      throw new Error(label + ": unterminated JSON string");
    }
    function value(depth) {
      need(depth <= 32 && ++nodes <= 200000, label + " JSON structural bound");
      ws(); const c = text[i];
      if (c === '"') return string();
      if (c === "{") {
        i++; ws(); const out = Object.create(null);
        if (text[i] === "}") { i++; return out; }
        for (;;) {
          ws(); const key = string();
          need(!Object.hasOwn(out, key), label + " repeated JSON key");
          ws(); need(text[i++] === ":", label + " JSON colon");
          out[key] = value(depth + 1); ws();
          const end = text[i++]; if (end === "}") return out;
          need(end === ",", label + " JSON object separator");
        }
      }
      if (c === "[") {
        i++; ws(); const out = [];
        if (text[i] === "]") { i++; return out; }
        for (;;) {
          out.push(value(depth + 1)); ws();
          const end = text[i++]; if (end === "]") return out;
          need(end === ",", label + " JSON array separator");
        }
      }
      for (const [word, val] of [["true", true], ["false", false], ["null", null]]) {
        if (text.slice(i, i + word.length) === word) { i += word.length; return val; }
      }
      const m = /^-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?/.exec(text.slice(i));
      need(!!m, label + " JSON value");
      i += m[0].length; const n = Number(m[0]);
      need(Number.isFinite(n), label + " finite JSON number"); return n;
    }
    const out = value(0); ws(); need(i === text.length, label + " trailing JSON");
    return out;
  }
  function safePath(path) {
    need(typeof path === "string" && path.length > 0 && path.length <= 4096 &&
         !path.includes("\0") && !path.includes("\\") && !path.startsWith("/"),
         "safe relative path");
    need(path.split("/").every(p => p !== "" && p !== "." && p !== ".."),
         "canonical relative path");
    for (let i = 0; i < path.length; i++) {
      const c = path.charCodeAt(i);
      if (c >= 0xd800 && c <= 0xdbff) {
        const d = path.charCodeAt(++i);
        need(d >= 0xdc00 && d <= 0xdfff, "unpaired path surrogate");
      } else need(c < 0xdc00 || c > 0xdfff, "unpaired path surrogate");
    }
    return path;
  }
  const crcTable = new Uint32Array(256);
  for (let i = 0; i < 256; i++) {
    let c = i; for (let j = 0; j < 8; j++) c = (c >>> 1) ^ (c & 1 ? 0xedb88320 : 0);
    crcTable[i] = c >>> 0;
  }
  function crc32(bytes) {
    let c = 0xffffffff;
    for (let i = 0; i < bytes.length; i++) c = (c >>> 8) ^ crcTable[(c ^ bytes[i]) & 255];
    return (c ^ 0xffffffff) >>> 0;
  }
  const u32le = (b, p) => (b[p] | (b[p+1] << 8) | (b[p+2] << 16) | (b[p+3] << 24)) >>> 0;
  function producerGunzip(gzip, rawBytes) {
    need(gzip.length >= 20 && gzip[0] === 31 && gzip[1] === 139 &&
         gzip[2] === 8 && gzip[3] === 0, "single producer gzip header");
    need(u32le(gzip, 4) === 0 && gzip[8] === 0, "mtime0/level6 gzip header");
    const trailer = gzip.length - 8;
    need(u32le(gzip, trailer + 4) === rawBytes, "gzip ISIZE");
    const compressed = gzip.subarray(10, trailer), raw = new Uint8Array(rawBytes);
    let offset = 0, endStatus = null;
    const inflater = new pako.Inflate({raw: true, chunkSize: 32768});
    inflater.onData = chunk => {
      need(chunk instanceof Uint8Array && offset + chunk.length <= rawBytes,
           "gzip output exceeds declared raw length");
      raw.set(chunk, offset); offset += chunk.length;
    };
    inflater.onEnd = status => {
      endStatus = status; inflater.err = status; inflater.msg = inflater.strm.msg;
    };
    need(inflater.push(compressed, true) && inflater.ended && endStatus === 0 &&
         inflater.err === 0, "complete raw DEFLATE stream");
    need(inflater.strm.total_in === compressed.length && inflater.strm.avail_in === 0 &&
         inflater.strm.total_out === rawBytes && offset === rawBytes,
         "DEFLATE exact input/output; no concatenated member or trailing bytes");
    need(crc32(raw) === u32le(gzip, trailer), "gzip CRC32");
    return raw;
  }
  function decode(log, options = {}) {
    need(typeof log === "string" && log.length <= 160 * MiB, "bounded log text");
    need(plain(options), "options object");
    const context = options.context || null;
    if (context !== null) {
      need(plain(context) && typeof context.run_id === "string" &&
           /^[0-9]+$/.test(context.run_id) && typeof context.job_id === "string" &&
           /^[0-9]+$/.test(context.job_id), "caller run/job provenance");
    }
    const rawCap = options.maxRawBytes === undefined ? 128 * MiB :
      nat(options.maxRawBytes, 128 * MiB, "consumer raw cap");
    const fileCap = options.maxFileBytes === undefined ? 64 * MiB :
      nat(options.maxFileBytes, 64 * MiB, "consumer file cap");
    const allowed = options.allowPaths ? new Set(options.allowPaths.map(safePath)) : null;
    let begin = null, end = null, state = 0, chunkMap = new Map(), markerCount = 0;
    const lines = log.split("\n");
    for (let line of lines) {
      if (line.endsWith("\r")) line = line.slice(0, -1);
      const stamp = /^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.[0-9]{1,9})?Z /.exec(line);
      if (stamp) line = line.slice(stamp[0].length);
      if (!line.startsWith("TERMINAL_GENERATED_")) continue;
      markerCount++;
      const space = line.indexOf(" "); need(space > 0, "frame delimiter");
      const kind = line.slice(0, space), payload = line.slice(space + 1);
      if (kind === "TERMINAL_GENERATED_BEGIN") {
        need(state === 0 && payload.length <= 16 * MiB, "one bounded BEGIN");
        begin = uniqueJSON(payload, "BEGIN");
        exactKeys(begin, ["raw", "gzip", "parts", "wire_bytes", "records"], "BEGIN");
        pinShape(begin.raw, rawCap, "raw"); pinShape(begin.gzip, 6 * MiB, "gzip");
        need(begin.raw.bytes > 0 && begin.gzip.bytes >= 20, "positive envelope lengths");
        nat(begin.parts, 256, "parts"); nat(begin.wire_bytes, 8 * MiB, "wire");
        need(begin.parts > 0 && begin.parts === Math.ceil(begin.wire_bytes / CHUNK) &&
             begin.wire_bytes === 4 * Math.ceil(begin.gzip.bytes / 3), "wire geometry");
        need(Array.isArray(begin.records) && begin.records.length <= 8192, "records bound");
        state = 1;
      } else if (kind === "TERMINAL_GENERATED_CHUNK") {
        need(state === 1 && payload.length <= CHUNK + 512, "CHUNK position/size");
        const c = uniqueJSON(payload, "CHUNK");
        exactKeys(c, ["index", "sha256", "data"], "CHUNK");
        nat(c.index, begin.parts - 1, "chunk index");
        need(!chunkMap.has(c.index), "duplicate chunk index");
        need(typeof c.data === "string" && c.data.length ===
             Math.min(CHUNK, begin.wire_bytes - c.index * CHUNK), "chunk exact length");
        need(typeof c.sha256 === "string" && /^[0-9a-f]{64}$/.test(c.sha256) &&
             H.sha256(ascii(c.data)) === c.sha256, "chunk SHA256");
        chunkMap.set(c.index, c.data);
      } else if (kind === "TERMINAL_GENERATED_END") {
        need(state === 1 && /^[0-9a-f]{64}$/.test(payload), "one END SHA256");
        end = payload; state = 2;
      } else need(false, "unknown generated frame");
    }
    need(state === 2 && begin && end, "NO_COMPLETE_GENERATED_EXPORT");
    need(chunkMap.size === begin.parts && markerCount === begin.parts + 2, "complete chunk set");
    const wire = Array.from({length: begin.parts}, (_, i) => {
      need(chunkMap.has(i), "missing indexed chunk"); return chunkMap.get(i);
    }).join("");
    need(wire.length === begin.wire_bytes && H.sha256(ascii(wire)) === end, "END whole-wire SHA256");
    const gzip = fromBase64(wire, begin.gzip.bytes);
    equalPin(identity(gzip), begin.gzip, "gzip");
    if (options.expectedGzip) equalPin(begin.gzip, options.expectedGzip, "external gzip");
    const raw = producerGunzip(gzip, begin.raw.bytes);
    equalPin(identity(raw), begin.raw, "raw");
    if (options.expectedRaw) equalPin(begin.raw, options.expectedRaw, "external raw");
    const envelope = uniqueJSON(asciiText(raw), "raw envelope");
    exactKeys(envelope, ["schema", "files"], "raw envelope");
    need(envelope.schema === "p196.terminal.generated-patch.v1" && plain(envelope.files),
         "generated-patch schema");
    const files = Object.create(null), seen = new Set(); let total = 0;
    for (const row of begin.records) {
      need(plain(row) && typeof row.deleted === "boolean", "record deletion flag");
      const path = safePath(row.path); need(!seen.has(path), "duplicate record path"); seen.add(path);
      if (allowed) need(allowed.has(path), "path outside caller allowlist");
      need(Object.hasOwn(envelope.files, path), "missing embedded file");
      const f = envelope.files[path];
      if (row.deleted) {
        exactKeys(row, ["path", "deleted"], "deleted record");
        exactKeys(f, ["deleted"], "deleted file"); need(f.deleted === true, "deletion agreement");
        files[path] = {deleted: true};
      } else {
        exactKeys(row, ["path", "deleted", "mode", "bytes", "sha256", "git_blob"], "file record");
        exactKeys(f, ["path", "deleted", "mode", "bytes", "sha256", "git_blob", "data"], "embedded file");
        need(row.mode === "100644" || row.mode === "100755", "regular Git mode");
        const wanted = {bytes: row.bytes, sha256: row.sha256, git_blob: row.git_blob};
        pinShape(wanted, fileCap, "file pin");
        for (const k of ["path", "deleted", "mode", "bytes", "sha256", "git_blob"])
          need(f[k] === row[k], "header/embedded file agreement");
        total += row.bytes; need(total <= 64 * MiB, "producer total-file cap");
        const bytes = fromBase64(f.data, row.bytes); equalPin(identity(bytes), wanted, "file " + path);
        files[path] = {deleted: false, mode: row.mode, ...wanted, data_base64: f.data};
      }
    }
    need(Object.keys(envelope.files).length === seen.size, "undeclared embedded file");
    if (options.expectedRecords) {
      need(JSON.stringify(begin.records) === JSON.stringify(options.expectedRecords),
           "external ordered GENERATED_FILES records");
    }
    const logPin = H.pin(log);
    if (options.expectedLog) equalPin(logPin, options.expectedLog, "external log");
    return {
      schema: "p196.terminal.generated-decoded.v1", status: "EXACT_GENERATED_FILES",
      source_maintenance_blob: "d7e40b3aa4db9e64d55578f80163026edb559334",
      provenance: {context, caller_supplied: context !== null, context_embedded_in_frames: false, log: logPin},
      transport: {parts: begin.parts, wire_bytes: begin.wire_bytes, wire_sha256: end,
                  gzip: begin.gzip, raw: begin.raw},
      records: begin.records, files, file_count: seen.size, regular_file_bytes: total,
      semantics: {patch_applied: false, maintenance_success_inferred: false,
                  native_readiness_inferred: false, original_job_acquired_by_decoder: false}
    };
  }
  return {decode, fromBase64, identity};
}
return makeTerminalGeneratedDecoder;

