"use strict";
const EXPECTED_RECOVERY_BINDINGS = {
  "renderer": {
    "git_blob": "d704522c2eb7f6bcc5c7248df8a2bc12cdd14a7b",
    "bytes": 22263,
    "sha256": "7e6c4a276aa00b90be1856db87db78247e13e9e22d354aec3be5ee28552932c0"
  },
  "sourceIndex": {
    "git_blob": "3faaa9e517e1e4b3ef8818b5615c66ce32561430",
    "bytes": 859444,
    "sha256": "e2dfbe14b989126388142fc81832ab5ea7fde9c55f7784488db078e0c799c130"
  },
  "publication": {
    "git_blob": "385002f3761f1bd5bb71d82e0704c8dfd30fcd3b",
    "bytes": 410934,
    "sha256": "9b58dd12da043b81084e0b7c0d752b4f8636117b3953cbafd44edcd090867a7f"
  },
  "targetIndex": {
    "git_blob": "935a62133fcb7f3330a63f2c649487c694a072d3",
    "bytes": 153929,
    "sha256": "79575cca1f4272a0fa8760c897c3c145643199a45a5cd370ce3048509c4f7b9c"
  },
  "trees": {
    "56": {
      "git_blob": "dfec4895f75af043641a22456300e486f06c26cc",
      "bytes": 853306,
      "sha256": "0044b0eb90890f4eb51f7b335306fa47a7baab16a5fba513c270370615701e8f"
    },
    "57": {
      "git_blob": "98295b447dcfbb48bf48533ec25572b79e1e1387",
      "bytes": 494562,
      "sha256": "78f8afc197f4baa30e855373e1e17ed6c4c3b8fae0222211cba59ae685ce85cd"
    },
    "58": {
      "git_blob": "51d85586fa940a3e7ea2f8e5f7dd6c5877b29731",
      "bytes": 661865,
      "sha256": "e61952456dbbb4a0e2f82a0483cb68c20fa77493dccb6d2feceda8fefe5b72e1"
    },
    "59": {
      "git_blob": "3d31167a457891ea4eaa5aa773b0209ccf755c94",
      "bytes": 450587,
      "sha256": "4dd9e9861c0cae39747285ef9ecf6620475ed5e7a32fe9b05e8e4160444e05e7"
    },
    "60": {
      "git_blob": "17f04ee39050ef71995bb3de2a3185b2dce563ea",
      "bytes": 711712,
      "sha256": "5d1045d55c990b24f880d89462fe0326104cac0d2a282f1eeaa5b56365fa06b3"
    },
    "61": {
      "git_blob": "f3a2f3580a5909750c259c4c7c2c0b812998caae",
      "bytes": 60527,
      "sha256": "0ebb2fb8bef6f1507d303506ce0ece6ded6602fdbcae186e5b4473526ad7d9e3"
    },
    "62": {
      "git_blob": "877549b1e711dc5c5b9e84cade2ad5c46fd790e8",
      "bytes": 16564,
      "sha256": "49c8abfac7d3011042affa4e6a26966fbc6772bf43a577a8f0fe125faefe0a2b"
    },
    "63": {
      "git_blob": "980627e4ff0b908d3b7be44618b3407e4d836dca",
      "bytes": 12555,
      "sha256": "8657a6ad6871becda3d6d4cbb2abca8a44d04b09c1d7228b0656ef8d90d2b578"
    },
    "64": {
      "git_blob": "cd9727dce179d307ff67ac6db7c8041851d4f68d",
      "bytes": 21492,
      "sha256": "d492d11a8de2269d7665bf44caf5c1820f47f8075306de4946aaf5f0c38f8df1"
    }
  }
};

function recoverFree65SourceBatch(inputs, targetControl, paths, completed, H) {
  "use strict";
  const expected = EXPECTED_RECOVERY_BINDINGS;
  const started = Date.now();
  const NS = "W20ScalarT240.Terminal22Selected16Free65";
  const STEM = "Terminal22Selected16Free65";
  const PREFIX = "P196.W20ScalarT240.";
  const SOURCE_PREFIX = "source/P196/W20ScalarT240/";
  const MAX_BATCH = 16;
  const MAX_BATCH_BYTES = 262144;
  const MAX_INPUT_BYTES = 8388608;
  const MAX_SINGLE_INPUT_BYTES = 1048576;
  const MAX_SOURCE_BYTES = 4194304;
  const MAX_BATCH_MS = 15000;
  const counts = {56:23729,57:15852,58:20396,59:13695,60:21884,61:2036,62:524,63:404,64:706};
  function assert(condition, label) {
    if (!condition) throw new Error(label);
  }
  function exactPin(actual, wanted) {
    return actual.git_blob === wanted.git_blob && actual.bytes === wanted.bytes && actual.sha256 === wanted.sha256;
  }
  function budget() {
    assert(Date.now() - started <= MAX_BATCH_MS, "byte recovery batch wall budget");
  }
  assert(inputs && Object.keys(inputs).sort().join(",") === "publication,renderer,sourceIndex,trees", "exact recovery input names");
  assert(Array.isArray(paths) && paths.length > 0 && paths.length <= MAX_BATCH, "bounded requested paths");
  assert(new Set(paths).size === paths.length, "unique requested paths");
  assert(Array.isArray(completed) && completed.length <= 309, "bounded completion ledger");
  assert(inputs.trees && Object.keys(inputs.trees).sort().join(",") === "56,57,58,59,60,61,62,63,64", "exact nine tree texts");
  let inputBytes = 0;
  function authenticate(text, wanted, label) {
    assert(typeof text === "string", "text input " + label);
    assert(text.length <= MAX_SINGLE_INPUT_BYTES, "input character prebound " + label);
    const actual = H.pin(text);
    assert(actual.bytes <= MAX_SINGLE_INPUT_BYTES, "individual input byte cap " + label);
    inputBytes += actual.bytes;
    assert(inputBytes <= MAX_INPUT_BYTES, "aggregate input byte cap");
    assert(exactPin(actual, wanted), "exact input identity " + label);
    budget();
    return actual;
  }
  authenticate(inputs.renderer, expected.renderer, "frozen renderer");
  authenticate(inputs.sourceIndex, expected.sourceIndex, "source index");
  authenticate(inputs.publication, expected.publication, "758-source publication");
  assert(typeof targetControl === "string" && targetControl.length <= MAX_SINGLE_INPUT_BYTES && exactPin(H.pin(targetControl), expected.targetIndex), "fixed309 target control");
  for (let s = 56; s <= 64; s++) authenticate(inputs.trees[s], expected.trees[s], "tree " + s);
  const index = JSON.parse(inputs.sourceIndex);
  const publication = JSON.parse(inputs.publication);
  const targetIndex = JSON.parse(targetControl);
  assert(index.modules === 1067 && index.files.length === 1067, "original1067 source index");
  assert(publication.source_files_full_readback === 758 && publication.source_readbacks.length === 758, "original758 publication boundary");
  assert(targetIndex.count === 309 && targetIndex.bytes === 2445129 && targetIndex.targets.length === 309, "fixed309 output boundary");
  const all = new Map(index.files.map(row => [row.path, row]));
  assert(all.size === 1067, "unique original source paths");
  const prior = new Map(publication.source_readbacks.map(row => [row.path, row]));
  assert(prior.size === 758, "unique original published paths");
  for (const [path,row] of prior) assert(all.has(path) && exactPin(row, all.get(path)), "unchanged prior identity " + path);
  const target = new Map(targetIndex.targets.map(row => [row.path, row]));
  assert(target.size === 309, "unique missing paths");
  const missing = index.files.filter(row => !prior.has(row.path));
  assert(missing.length === 309 && missing.reduce((n,row) => n + row.bytes, 0) === 2445129, "exact complement of prior publication");
  assert(JSON.stringify(missing.map(row => row.path)) === JSON.stringify(targetIndex.targets.map(row => row.path)), "exact missing output order");
  for (const [path,row] of target) {
    assert(all.has(path) && !prior.has(path) && exactPin(row.pin, all.get(path)), "fixed missing identity " + path);
    assert(row.module === all.get(path).module && row.phase === all.get(path).phase && row.category === all.get(path).category, "fixed missing module metadata " + path);
  }
  const already = new Set();
  let retainedBytes = 0;
  for (const row of completed) {
    assert(row && target.has(row.path) && !already.has(row.path), "unique completed missing target");
    assert(row.status === "REMOTE_FULL_READBACK" && exactPin(row.pin, target.get(row.path).pin), "exact completed recovery ledger");
    already.add(row.path);
    retainedBytes += row.pin.bytes;
  }
  for (const path of paths) assert(target.has(path) && !prior.has(path) && !already.has(path), "only still-missing requested target " + path);
  const requested = paths.map(path => all.get(path));
  assert(requested.reduce((n,row) => n + row.bytes, 0) <= MAX_BATCH_BYTES, "fixed requested byte budget");
  assert(retainedBytes + requested.reduce((n,row) => n + row.bytes, 0) <= MAX_SOURCE_BYTES, "aggregate restored source cap");
  const rowCache = new Map();
  function rowsAt(s) {
    if (rowCache.has(s)) return rowCache.get(s);
    assert(s >= 56 && s <= 64, "literal phase range");
    const text = inputs.trees[s];
    const header = "def freshTree" + s + " : PrefixTree :=\n";
    const start = text.indexOf(header);
    const end = text.indexOf("\ndef freshAt" + s + " :", start + header.length);
    assert(start >= 0 && end > start && text.indexOf(header, start + 1) < 0, "unique exact tree declaration");
    const literal = text.slice(start + header.length, end).trim();
    let p = 0;
    const rows = [];
    function ws() { while (p < literal.length && /\s/.test(literal[p])) p++; }
    function word(token) {
      ws();
      assert(literal.startsWith(token, p), "literal constructor " + token);
      p += token.length;
    }
    function row() {
      ws();
      const match = /^\[(?:\d+(?:,\d+)*)?\]/.exec(literal.slice(p));
      assert(match !== null, "exact numeric row literal");
      p += match[0].length;
      const q = JSON.parse(match[0]);
      assert(q.length === 15 - (Math.floor((s - 1) / 4) - 5), "retained row depth");
      assert(q.every(x => Number.isInteger(x) && x >= 0 && x <= 18), "retained numeric literal range");
      return q;
    }
    function tree(depth) {
      assert(depth <= 32, "bounded literal tree depth");
      ws();
      if (literal.startsWith(".empty", p)) { p += 6; return; }
      word("("); word(".node");
      tree(depth + 1);
      rows.push(row());
      assert(rows.length <= counts[s], "literal node count cap");
      tree(depth + 1);
      word(")");
    }
    tree(0); ws();
    assert(p === literal.length && rows.length === counts[s], "complete retained literal tree");
    function lexLess(a,b) {
      for (let i = 0; i < a.length; i++) {
        if (a[i] !== b[i]) return a[i] < b[i];
      }
      return false;
    }
    assert(rows.every((q,i) => i === 0 || lexLess(rows[i-1],q)), "original strict literal order");
    budget();
    rowCache.set(s, rows);
    return rows;
  }
  function listNat(q) { return "[" + q.join(",") + "]"; }
  function listRows(qs) { return qs.length ? "[" + qs.map(listNat).join(",\n  ") + "]" : "[]"; }
  function rightAppend(names) {
    assert(names.length > 0, "nonempty retained append");
    let answer = names[names.length - 1];
    for (let i = names.length - 2; i >= 0; i--) answer = names[i] + " ++ (" + answer + ")";
    return answer;
  }
  function combine(s, proofs) {
    assert(proofs.length > 0, "nonempty retained proof composition");
    let answer = proofs[proofs.length - 1];
    const head = "append_sources " + s + " _ _ _ _ ";
    for (let i = proofs.length - 2; i >= 0; i--) answer = "(" + head + proofs[i] + "\n    " + answer + ")";
    return answer;
  }
  function lateClaim(s, source) {
    return "forestStepClaim " + s + " " + source + " joined" + (s + 1) + "\n" +
      "      (Terminal53Stronger79.terminalGuard " + (s + 1) + ")";
  }
  class Module {
    constructor(suffix, imports) {
      this.name = STEM + suffix;
      this.imports = imports.map(name => PREFIX + name);
      this.text = this.imports.map(name => "import " + name + "\n").join("");
      this.text += "\nnamespace " + NS + "\n" +
        "open ExceptionalPrefix PrefixWindow45 PrefixTreeMembership PrefixTreeForest\n" +
        "open ActualGuardedTripleForests\n" +
        "set_option autoImplicit false\n" +
        "set_option Elab.async false\n" +
        "set_option maxHeartbeats 16000000\n" +
        "set_option maxRecDepth 100000\n\n";
      this.prints = [];
      this.declarations = 0;
    }
    decl(name, signature, body, printed) {
      let separator;
      if (body.startsWith("  by\n")) { separator = " := "; body = body.slice(2); }
      else separator = " :=\n";
      this.text += signature + separator + body + "\n\n";
      this.declarations++;
      if (printed) this.prints.push(NS + "." + name);
    }
    finish() {
      this.text += this.prints.map(name => "#print axioms " + name + "\n").join("");
      this.text += "\nend " + NS + "\n";
      return this.text;
    }
  }
  function group(s, g) {
    const rows = rowsAt(s);
    const groupRows = rows.slice(g * 256, (g + 1) * 256);
    assert(groupRows.length > 0, "existing nonempty source group");
    const suffix = "Group" + s + "_" + String(g).padStart(3,"0");
    const m = new Module(suffix, [STEM + "Tree" + (s + 1)]);
    const names = [], proofs = [];
    for (let i = 0; i < groupRows.length; i += 32) {
      const chunk = groupRows.slice(i, i + 32);
      const tag = s + "_" + String(g * 8 + i / 32).padStart(4,"0");
      const name = "partRows" + tag, proof = "partStep" + tag;
      names.push(name); proofs.push(proof);
      m.decl(name, "def " + name + " : List (List Nat)", "  " + listRows(chunk), false);
      m.decl(proof, "theorem " + proof + " :\n    " + lateClaim(s,name),
        "  by\n  unfold forestStepClaim\n  decide +kernel", false);
    }
    const tag = s + "_" + String(g).padStart(3,"0");
    const name = "groupRows" + tag, proof = "groupStep" + tag;
    m.decl(name, "def " + name + " : List (List Nat)", "  " + rightAppend(names), false);
    m.decl(proof, "theorem " + proof + " :\n    " + lateClaim(s,name),
      "  by\n  unfold " + name + "\n  exact " + combine(s,proofs), true);
    return m;
  }
  function step(s) {
    const count = Math.ceil(counts[s] / 256);
    const groupNames = [], groupProofs = [], imports = [STEM + "Tree" + s];
    for (let g = 0; g < count; g++) {
      const tag = s + "_" + String(g).padStart(3,"0");
      groupNames.push("groupRows" + tag); groupProofs.push("groupStep" + tag);
      imports.push(STEM + "Group" + tag);
    }
    const m = new Module("Step" + s, imports);
    m.decl("partition" + s, "theorem partition" + s + " : freshAt" + s + " =\n    " + rightAppend(groupNames),
      "  by\n  rfl", false);
    m.decl("freshStep" + s, "theorem freshStep" + s + " :\n    " + lateClaim(s,"freshAt" + s),
      "  by\n  rewrite [partition" + s + "]\n  exact " + combine(s,groupProofs), true);
    const body = "  by\n" +
      "  have oldStep := Terminal53Stronger79LateDelta.steps " + s + " (by decide) (by decide)\n" +
      "  have oldExtended := extend_right " + s + "\n" +
      "    (forestMembers (Terminal53Stronger79LateDelta.forests " + s + "))\n" +
      "    (Terminal53Stronger79LateDelta.forests " + (s + 1) + ") (.leaf freshTree" + (s + 1) + ")\n" +
      "    (Terminal53Stronger79.terminalGuard " + (s + 1) + ") oldStep\n" +
      "  exact append_sources " + s + "\n" +
      "    (forestMembers (Terminal53Stronger79LateDelta.forests " + s + ")) freshAt" + s + "\n" +
      "    joined" + (s + 1) + " (Terminal53Stronger79.terminalGuard " + (s + 1) + ")\n" +
      "    oldExtended freshStep" + s;
    m.decl("step" + s, "theorem step" + s + " :\n    " + lateClaim(s,"at" + s), body, true);
    return m;
  }
  function finite() {
    const imports = [];
    for (let s = 25; s <= 64; s++) imports.push(STEM + "Step" + s);
    const m = new Module("Finite", imports);
    let body = "  match s with\n";
    for (let s = 25; s <= 65; s++) body += "  | " + s + " => joined" + s + "\n";
    body += "  | _ => .leaf .empty";
    m.decl("forests", "def forests (s : Nat) : Forest", body, false);
    m.decl("at", "def at (s : Nat) : List (List Nat)", "  forestMembers (forests s)", false);
    function casesBody(lo,hi) {
      const phases = [];
      for (let s = lo; s <= hi; s++) phases.push(s);
      return "  by\n  have hphase : " + phases.map(s => "s=" + s).join(" ∨ ") + " := by omega\n" +
        "  rcases hphase with " + phases.map(() => "rfl").join(" | ") + "\n" +
        phases.map(s => "  · exact step" + s).join("\n");
    }
    m.decl("steps",
      "theorem steps (s : Nat) (hs25 : 25≤s) (hs52 : s≤52) :\n" +
      "    guardedTripleForestStepClaim s (at s) (oneStops (s+1)) (twoStops (s+1))\n" +
      "      (.join (threeStops (s+1)) (forests (s+1)))\n" +
      "      (fun _ _ => true) (oneGuard (s+1))",
      casesBody(25,52), true);
    m.decl("lateSteps",
      "theorem lateSteps (s : Nat) (hs53 : 53≤s) (hs64 : s≤64) :\n" +
      "    forestStepClaim s (at s) (forests (s+1))\n" +
      "      (Terminal53Stronger79.terminalGuard (s+1))",
      casesBody(53,64), true);
    m.decl("empty65", "theorem empty65 : forestMembers (forests 65)=[]", "  by\n  rfl", true);
    return m;
  }
  const outputs = [];
  let outputBytes = 0;
  for (const wanted of requested) {
    budget();
    const base = wanted.module.slice(PREFIX.length);
    assert(wanted.module.startsWith(PREFIX) && wanted.path === SOURCE_PREFIX + base + ".lean.txt", "fixed module/path relation");
    let m, match;
    if ((match = new RegExp("^" + STEM + "Group(\\d+)_(\\d{3})$").exec(base))) {
      const s = Number(match[1]), g = Number(match[2]);
      assert(s >= 56 && s <= 64 && (s > 56 || g === 92), "only fixed missing late groups");
      m = group(s,g);
    } else if ((match = new RegExp("^" + STEM + "Step(\\d+)$").exec(base))) {
      const s = Number(match[1]);
      assert(s >= 56 && s <= 64, "only fixed missing late steps");
      m = step(s);
    } else {
      assert(base === STEM + "Finite", "only fixed aggregate");
      m = finite();
    }
    const text = m.finish(), actual = H.pin(text);
    assert(exactPin(actual,wanted), "exact recovered source bytes " + wanted.path);
    assert(m.declarations === wanted.declarations, "retained declaration count " + wanted.path);
    assert(JSON.stringify(m.imports) === JSON.stringify(wanted.imports), "retained exact imports " + wanted.path);
    assert(JSON.stringify(m.prints) === JSON.stringify(wanted.axiom_commands), "retained exact prints " + wanted.path);
    outputBytes += actual.bytes;
    assert(outputBytes <= MAX_BATCH_BYTES, "rendered batch byte cap");
    budget();
    outputs.push({path:wanted.path,pin:actual,text,source_status:"NOT_INVOKED",status:"EXACT_BYTES_RECOVERED_NOT_PUBLISHED"});
  }
  return {
    schema:"p196-free65-fixed-source-byte-recovery-batch-v1",
    status:"EXACT_FIXED_BYTES_RECOVERED_NOT_PUBLISHED",
    outputs,
    requested_paths:paths,
    input_bytes:inputBytes,
    output_bytes:outputBytes,
    elapsed_ms:Date.now()-started,
    old_published_sources_unchanged:758,
    transition_calls:0,
    classifier_calls:0,
    extraction_calls:0,
    old_generator_main_calls:0,
    Lean_or_kernel_calls:0,
    network_or_filesystem_calls:0
  };
}
