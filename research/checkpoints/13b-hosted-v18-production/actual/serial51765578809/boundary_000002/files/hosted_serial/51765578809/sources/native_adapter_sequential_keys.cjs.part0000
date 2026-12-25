'use strict';
// Requiring this file never evaluates a stored source. Only runOnce may do so.
const fs = require('node:fs'), path = require('node:path'), crypto = require('node:crypto');
const PINS = Object.freeze({
  bootstrap: '70f51283c76363c6fefc07f8106d5e88494e7b63ff72613604ab671b738a8163',
  controller: '36a73b069f62a7a9c8c48a233f86757146d5e7c424eba28eb4a6b70f5411f137',
  factory: '10b6c00b3803de8eb33d6f70d04c0acf6fc14a4c08e192ac3b09f171e36befd5',
  proof: '7a9a49836fb7bdd3c9487e466b033e37283076bb450d522afadae915075f0ec8',
  input: '5f49887d496ce7daf61b5aea13d0bf44fa39127c50552c2387133975a7a33b81'
});
const KEYS = Object.freeze({
  controller: 'p196_current_q0_certified_backtrack_source',
  factory: 'p196_make_neutral_pair_cycle_opening_core03_v16_parent_source',
  proof: 'p196_current_q0_accepted_proof_binding', input: 'p196_current_q0_forward_prepared_input',
  state: 'p196_neutral_pair_cycle_opening_core03_v16_state',
  cursor: 'p196_neutral_pair_cycle_opening_core03_v16_compact',
  intent: 'p196_current_q0_backtrack_intent_',
  attempt: 'p196_current_q0_certified_backtrack_attempt_',
  result: 'p196_current_q0_certified_backtrack_control_'
});
const ACCEPTED = 'ACCEPTED_STRICT_KERNEL_REPLAY_ACTUAL_ORIGINAL_BYTES_AND_INDEPENDENT_FINAL_SEMANTIC_BINDING';
const RUN_DIRECTORY = '/workspace/scratch/13b237540e65/p196_native_recovery/q0_mass_frame_repair01';
const own = (x, k) => Object.prototype.hasOwnProperty.call(x, k);
const assert = (ok, message) => { if (!ok) throw new Error(message); };
const sha = x => crypto.createHash('sha256').update(x).digest('hex');
const canonical = x => JSON.stringify(x) + '\n';
const plain = x => x !== null && typeof x === 'object' && !Array.isArray(x) &&
  (Object.getPrototypeOf(x) === Object.prototype || Object.getPrototypeOf(x) === null);

// JSON-compatible values plus undefined diagnostics and holes are lossless.
// Unsupported values are rejected, never silently dropped or converted.
function encode(x, seen = new Set()) {
  if (x === null || typeof x === 'string' || typeof x === 'boolean') return x;
  if (x === undefined) return ['undefined'];
  if (typeof x === 'number') {
    if (Object.is(x, -0)) return ['number', '-0'];
    if (!Number.isFinite(x)) return ['number', String(x)];
    return x;
  }
  assert(typeof x === 'object' && !seen.has(x), 'unsupported or cyclic stored value');
  assert(Object.getOwnPropertySymbols(x).length === 0, 'symbol property');
  seen.add(x);
  let out;
  if (Array.isArray(x)) {
    assert(Object.getPrototypeOf(x) === Array.prototype, 'custom array');
    for (const k of Object.getOwnPropertyNames(x)) {
      if (k === 'length') continue;
      const d = Object.getOwnPropertyDescriptor(x, k);
      assert(/^(0|[1-9][0-9]*)$/.test(k) && Number(k) < x.length && String(Number(k)) === k &&
        own(d, 'value') && d.enumerable, 'nonstandard array property');
    }
    const cells = [];
    for (let i = 0; i < x.length; i++) cells.push(own(x, i) ? encode(x[i], seen) : ['hole']);
    out = ['array', cells];
  } else {
    assert(plain(x), 'custom object');
    out = ['object', Object.getPrototypeOf(x) === null ? 0 : 1, Object.getOwnPropertyNames(x).map(k => {
      const d = Object.getOwnPropertyDescriptor(x, k);
      assert(own(d, 'value') && d.enumerable, 'accessor or hidden property');
      return [k, encode(d.value, seen)];
    })];
  }
  seen.delete(x); return out;
}
function decode(x) {
  if (x === null || typeof x === 'string' || typeof x === 'boolean') return x;
  if (typeof x === 'number') { assert(Number.isFinite(x), 'invalid JSON number'); return x; }
  assert(Array.isArray(x), 'invalid tagged value');
  if (x[0] === 'undefined' && x.length === 1) return undefined;
  if (x[0] === 'number' && x.length === 2) {
    const n = { '-0': -0, NaN: NaN, Infinity: Infinity, '-Infinity': -Infinity };
    assert(typeof x[1] === 'string' && own(n, x[1]), 'invalid number tag'); return n[x[1]];
  }
  if (x[0] === 'array' && x.length === 2 && Array.isArray(x[1])) {
    const a = new Array(x[1].length);
    x[1].forEach((v, i) => { if (!(Array.isArray(v) && v.length === 1 && v[0] === 'hole')) a[i] = decode(v); });
    return a;
  }
  assert(x[0] === 'object' && x.length === 3 && [0, 1].includes(x[1]) && Array.isArray(x[2]), 'invalid object tag');
  const o = x[1] === 0 ? Object.create(null) : {};
  for (const e of x[2]) {
    assert(Array.isArray(e) && e.length === 2 && typeof e[0] === 'string' && !own(o, e[0]), 'invalid property');
    Object.defineProperty(o, e[0], { value: decode(e[1]), enumerable: true, writable: true, configurable: true });
  }
  return o;
}
const clone = x => decode(encode(x));
function syncDir(dir) { const fd = fs.openSync(dir, 'r'); try { fs.fsyncSync(fd); } finally { fs.closeSync(fd); } }
function mkdir(dir) {
  if (fs.existsSync(dir)) { assert(fs.lstatSync(dir).isDirectory(), 'directory expected'); return; }
  const parent = path.dirname(dir); mkdir(parent);
  try { fs.mkdirSync(dir, { mode: 0o700 }); } catch (e) { if (e.code !== 'EEXIST') throw e; }
  assert(fs.lstatSync(dir).isDirectory(), 'directory expected'); syncDir(dir); syncDir(parent);
}
let serial = 0;
function atomicWrite(file, text, replace = true) {
  const dir = path.dirname(file); mkdir(dir);
  const temp = file + '.tmp-' + process.pid + '-' + Date.now() + '-' + (++serial);
  let fd;
  try {
    fd = fs.openSync(temp, 'wx', 0o600); fs.writeFileSync(fd, text, 'utf8'); fs.fsyncSync(fd); fs.closeSync(fd); fd = undefined;
    if (replace) fs.renameSync(temp, file); else { fs.linkSync(temp, file); fs.unlinkSync(temp); }
    syncDir(dir);
  } catch (e) { if (fd !== undefined) fs.closeSync(fd); try { fs.unlinkSync(temp); } catch (_) {} throw e; }
}
function readText(file) {
  assert(fs.lstatSync(file).isFile(), 'regular file expected: ' + file);
  const b = fs.readFileSync(file), t = b.toString('utf8');
  assert(Buffer.from(t, 'utf8').equals(b), 'invalid UTF-8'); return t;
}
function openStore(options = {}) {
  const bootstrapFile = path.resolve(options.bootstrap || path.join(__dirname, 'bootstrap_store.json'));
  const journal = path.resolve(options.journal || path.join(__dirname, 'native_journal'));
  const text = readText(bootstrapFile); assert(sha(text) === PINS.bootstrap, 'bootstrap digest mismatch');
  const base = JSON.parse(text); assert(plain(base) && Object.keys(base).length === 296, 'flat exact bootstrap expected');
  const valuesDir = path.join(journal, 'values');
  const keyFile = key => { assert(typeof key === 'string' && key.length > 0, 'store key required'); return path.join(valuesDir, sha(key) + '.json'); };
  function record(file) {
    const r = JSON.parse(readText(file));
    assert(r.schema === 'p196-native-value-v1' && typeof r.key === 'string' && path.basename(file) === sha(r.key) + '.json' &&
      r.payload_sha256 === sha(canonical(r.payload)), 'journal integrity failure'); decode(r.payload); return r;
  }
  function records() { return fs.existsSync(valuesDir) ? fs.readdirSync(valuesDir).filter(n => n.endsWith('.json')).map(n => record(path.join(valuesDir, n))) : []; }
  function has(key) { return fs.existsSync(keyFile(key)) || own(base, key); }
  function load(key) {
    const f = keyFile(key); if (fs.existsSync(f)) { const r = record(f); assert(r.key === key, 'key mismatch'); return decode(r.payload); }
    return own(base, key) ? clone(base[key]) : undefined;
  }
  function store(key, value) {
    assert(!options.readOnly, 'read-only store'); const payload = encode(value);
    atomicWrite(keyFile(key), canonical({ schema: 'p196-native-value-v1', key, payload_sha256: sha(canonical(payload)), payload }));
  }
  return { bootstrapFile, journal, has, load, store, records,
    keys: () => {
      const keys = Object.keys(base);
      if (fs.existsSync(valuesDir)) {
        for (const n of fs.readdirSync(valuesDir).filter(n => n.endsWith('.json'))) {
          keys.push(record(path.join(valuesDir, n)).key);
        }
      }
      return [...new Set(keys)];
    } };
}
function offsetKeys(offset) {
  assert(offset === 0 || offset === 2, 'offset must be 0 or 2');
  return { intent: KEYS.intent + offset, attempt: KEYS.attempt + offset, result: KEYS.result + offset };
}
function runPaths(s, offset) { return { marker: path.join(s.journal, 'runs', 'offset' + offset + '.claim.json'), outcome: path.join(s.journal, 'runs', 'offset' + offset + '.outcome.json') }; }
function unclaimed(s, offset) {
  const k = offsetKeys(offset), f = runPaths(s, offset);
  assert(!fs.existsSync(f.marker) && !fs.existsSync(f.outcome) && !s.has(k.attempt) && !s.has(k.result), 'existing marker/attempt/result: no automatic retry');
}
function fixedRunLocation(s) {
  assert(s.bootstrapFile === path.join(RUN_DIRECTORY, 'bootstrap_store.json') && s.journal === path.join(RUN_DIRECTORY, 'native_journal'), 'run and intent must use the single fixed durable journal');
}
function readIntent(options, offset) {
  assert(typeof options.intentFile === 'string' && /^[a-f0-9]{64}$/.test(options.intentSha256 || '') && /^[a-f0-9]{40}$/.test(options.intentCommit || ''), 'external intent file/hash/commit required');
  const text = readText(path.resolve(options.intentFile)), doc = JSON.parse(text);
  assert(plain(doc) && !own(doc, 'external_record') && text === canonical(doc) && sha(text) === options.intentSha256, 'exact canonical bare intent required');
  assert(doc.schema === 'p196-held-q0-certified-backtrack-intent-v1' && doc.status === 'PREEXECUTION_INTENT_SAVED' && doc.offset === offset, 'intent scope mismatch');
  return { ...doc, external_record: { commit: options.intentCommit, document_sha256: options.intentSha256 } };
}
function validateSources(s, offset, intent) {
  const controller = s.load(KEYS.controller), factory = s.load(KEYS.factory);
  assert(typeof controller === 'string' && sha(controller) === PINS.controller, 'controller digest mismatch');
  assert(typeof factory === 'string' && sha(factory) === PINS.factory, 'factory digest mismatch');
  const proof = s.load(KEYS.proof), input = s.load(KEYS.input);
  assert(proof && sha(JSON.stringify(proof.record, null, 2) + '\n') === PINS.proof && proof.record.status === ACCEPTED, 'accepted proof mismatch');
  assert(proof.input_sha256 === PINS.input && sha(canonical(input)) === PINS.input, 'input digest mismatch');
  assert(proof.endpoints[offset] === 'NeutralNineForwardSearch.HeldQ0.no_cap_offset' + offset, 'endpoint mismatch');
  const regions = input.offsets.filter(r => r.offset === offset);
  assert(regions.length === 1 && regions[0].mass_value === 3 && regions[0].charge_value === 3, 'residue scope mismatch');
  const fullSha = sha(canonical(s.load(KEYS.state + offset))), cursor = s.load(KEYS.cursor + offset), cursorSha = sha(canonical(cursor));
  assert(fullSha === regions[0].state_sha256 && cursor.mode === 'descend', 'original branch mismatch');
  assert(intent.source_full_sha256 === fullSha && intent.source_cursor_sha256 === cursorSha && intent.controller_sha256 === PINS.controller && intent.factory_sha256 === PINS.factory, 'intent source mismatch');
  return { controller, fullSha, cursorSha };
}
function saveIntent(options) {
  const s = openStore(options), k = offsetKeys(options.offset); fixedRunLocation(s); unclaimed(s, options.offset);
  assert(!s.has(k.intent), 'intent already saved'); const intent = readIntent(options, options.offset);
  validateSources(s, options.offset, intent); s.store(k.intent, intent);
  return { status: 'INTENT_DURABLY_SAVED_NO_CONTROLLER', offset: options.offset, document_sha256: options.intentSha256 };
}
function runOnce(options) {
  const offset = options.offset, k = offsetKeys(offset), s = openStore(options);
  fixedRunLocation(s);
  assert(/^[a-f0-9]{64}$/.test(options.adapterSha256 || '') && sha(readText(__filename)) === options.adapterSha256, 'externally pinned adapter required');
  unclaimed(s, offset);
  const allowed = new Set([0, 2].flatMap(n => [KEYS.intent + n, KEYS.attempt + n, KEYS.result + n]));
  for (const r of s.records()) assert(allowed.has(r.key), 'runtime bootstrap override forbidden');
  const intent = s.load(k.intent), external = readIntent(options, offset);
  assert(intent && canonical(intent) === canonical(external), 'independently saved exact intent required');
  const v = validateSources(s, offset, intent), files = runPaths(s, offset);
  const snapshot = new Map(s.keys().map(key => [key, s.load(key)]));
  const marker = { schema: 'p196-native-q0-once-marker-v1', status: 'CLAIMED_NEVER_AUTO_RETRY', offset,
    claimed_at_utc: new Date().toISOString(), bootstrap_sha256: PINS.bootstrap, adapter_sha256: options.adapterSha256,
    controller_sha256: PINS.controller, factory_sha256: PINS.factory, proof_sha256: PINS.proof, input_sha256: PINS.input,
    source_full_sha256: v.fullSha, source_cursor_sha256: v.cursorSha, external_intent: intent.external_record };
  let claimed = false, markerFd;
  try {
    mkdir(path.dirname(files.marker));
    markerFd = fs.openSync(files.marker, 'wx', 0o600); claimed = true;
    fs.writeFileSync(markerFd, canonical(marker), 'utf8'); fs.fsyncSync(markerFd); fs.closeSync(markerFd); markerFd = undefined;
    syncDir(path.dirname(files.marker));
    // This permanent marker is never removed, even on process loss or error.
    assert(!s.has(k.attempt) && !s.has(k.result), 'attempt/result appeared before evaluation');
    const load = key => (key === k.attempt || key === k.result) ? s.load(key) : clone(snapshot.get(key));
    const store = (key, value) => {
      assert(key === k.attempt || key === k.result, 'controller write outside its two result keys');
      if (key === k.result) assert(!s.has(key), 'result overwrite forbidden');
      s.store(key, value);
    };
    // The only stored-source evaluation is AFTER the fsynced exclusive claim.
    const controller = Function('load', 'store', '"use strict"; return (' + v.controller + ');')(load, store);
    assert(typeof controller === 'function', 'controller is not callable');
    const returned = controller(offset);
    assert(!returned || typeof returned.then !== 'function', 'unexpected async controller');
    const attempt = s.load(k.attempt), result = s.load(k.result);
    assert(attempt && attempt.status === 'COMPLETED' && result && attempt.result_sha256 === sha(canonical(result)), 'incomplete durable result');
    assert(result.offset === offset && result.production_activated === false && result.query_repeated === false && result.production_decisions === 0, 'unexpected production effect');
    const outcome = { schema: 'p196-native-q0-outcome-v1', status: 'COMPLETED_NOT_PROMOTED', offset,
      finished_at_utc: new Date().toISOString(), marker: files.marker, result_sha256: attempt.result_sha256, returned };
    atomicWrite(files.outcome, canonical(outcome), false); return outcome;
  } catch (error) {
    if (markerFd !== undefined) { try { fs.closeSync(markerFd); } catch (_) {} }
    error.native_marker = fs.existsSync(files.marker) ? files.marker : null;
    if (claimed) {
      const failure = { schema: 'p196-native-q0-outcome-v1', status: 'ERROR_NO_AUTOMATIC_RETRY', offset,
        finished_at_utc: new Date().toISOString(), marker: files.marker,
        error: { name: error.name, message: error.message, stack: error.stack },
        attempt_present: s.has(k.attempt), result_present: s.has(k.result) };
      try { atomicWrite(files.outcome, canonical(failure), false); }
      catch (persistError) { error.outcome_persistence_error = persistError.message; }
    }
    throw error;
  }
}
function inspectStore(options = {}) {
  const s = openStore({ ...options, readOnly: true });
  if (options.key !== undefined) return { key: options.key, present: s.has(options.key), encoded_value: encode(s.load(options.key)) };
  return { schema: 'p196-native-inspection-v1', bootstrap_sha256: PINS.bootstrap, values: s.keys().length,
    journal_records: s.records().map(r => ({ key: r.key, payload_sha256: r.payload_sha256 })),
    runs: [0, 2].map(offset => { const k = offsetKeys(offset), f = runPaths(s, offset); return { offset,
      marker_present: fs.existsSync(f.marker), outcome_present: fs.existsSync(f.outcome), attempt_present: s.has(k.attempt), result_present: s.has(k.result) }; }) };
}
function exportStore(options) {
  const s = openStore({ ...options, readOnly: true }); assert(typeof options.out === 'string', 'new export path required');
  const file = path.resolve(options.out);
  assert(file !== s.bootstrapFile && file !== s.journal && !file.startsWith(s.journal + path.sep), 'export must be outside bootstrap/journal');
  const entries = s.keys().map(key => ({ key, encoded_value: encode(s.load(key)) }));
  const text = canonical({ schema: 'p196-native-lossless-export-v1', bootstrap_sha256: PINS.bootstrap, entries });
  atomicWrite(file, text, false);
  return { status: 'EXPORTED_NO_CONTROLLER', file, sha256: sha(text), bytes: Buffer.byteLength(text), values: entries.length };
}
function decodeExport(document) {
  assert(document.schema === 'p196-native-lossless-export-v1' && document.bootstrap_sha256 === PINS.bootstrap && Array.isArray(document.entries), 'invalid export');
  const values = Object.create(null);
  for (const e of document.entries) { assert(typeof e.key === 'string' && !own(values, e.key), 'duplicate export key'); values[e.key] = decode(e.encoded_value); }
  return values;
}
function parseArgs(args) {
  const names = { '--bootstrap': 'bootstrap', '--journal': 'journal', '--offset': 'offset', '--key': 'key', '--out': 'out',
    '--adapter-sha256': 'adapterSha256', '--intent-file': 'intentFile', '--intent-sha256': 'intentSha256', '--intent-commit': 'intentCommit' };
  const options = {};
  for (let i = 0; i < args.length; i += 2) {
    assert(own(names, args[i]), 'unknown option');
    const n = names[args[i]]; assert(!own(options, n) && i + 1 < args.length, 'duplicate or incomplete option'); options[n] = args[i + 1];
  }
  if (own(options, 'offset')) { assert(options.offset === '0' || options.offset === '2', 'exact offset required'); options.offset = Number(options.offset); }
  return options;
}
module.exports = Object.freeze({ PINS, KEYS, openStore, saveIntent, runOnce, inspectStore, exportStore, decodeExport });
if (require.main === module) {
  try {
    const command = process.argv[2], options = parseArgs(process.argv.slice(3));
    const commands = { inspect: inspectStore, export: exportStore, 'save-intent': saveIntent, run: runOnce };
    assert(own(commands, command), 'command must be inspect, export, save-intent or run'); process.stdout.write(canonical(commands[command](options)));
  } catch (error) {
    process.stderr.write(canonical({ status: error.native_marker ? 'CLAIM_PRESENT_NO_AUTOMATIC_RETRY' : 'REJECTED_NO_AUTOMATIC_RETRY',
      error: error.message, marker: error.native_marker || null, outcome_persistence_error: error.outcome_persistence_error || null })); process.exitCode = 1;
  }
}
