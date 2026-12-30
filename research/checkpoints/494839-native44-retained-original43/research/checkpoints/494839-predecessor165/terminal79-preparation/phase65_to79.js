function decideTerminal65FourPrefixesThrough79(leftRows, limits = {}) {
  "use strict";
  const assert = (value, message) => {
    if (!value) throw new Error("INPUT_OR_INVARIANT: " + message);
  };
  const nat = (n, lo, hi) => Number.isSafeInteger(n) && lo <= n && n <= hi;
  const cap = {max_states: 28959, max_transition_attempts: 57916,
    max_elapsed_ms: 10000, ...limits};
  assert(Object.keys(cap).length === 3, "only declared resource limits");
  assert(nat(cap.max_states, 6859, 28959), "state limit cannot widen");
  assert(nat(cap.max_transition_attempts, 1, 57916), "transition limit cannot widen");
  assert(nat(cap.max_elapsed_ms, 1, 10000), "elapsed limit cannot widen");
  assert(Array.isArray(leftRows) && leftRows.length === 8 &&
    leftRows.every(row => Array.isArray(row) && row.length === 20 &&
      row.every(x => nat(x, 0, 18))), "exact eight bounded physical port rows");

  // These are literal translations of Spec. No scalar cell is appended.
  function norm(xs, c) {
    const digits = [];
    for (const x of xs) {
      digits.push((x + c) % 10);
      c = Math.floor((x + c) / 10);
    }
    return {digits, carry: c};
  }
  const leftRow = t => leftRows[t % 8];
  const cut = t => Math.floor((t + 3) / 4);
  const advance = t => t % 4 === 0 ? 1 : 0;
  const clock = t => t % 2 === 0 ? 1 : 0;
  function leftLow(t, j) {
    const r = leftRow(t);
    const c = norm(r.concat(r), 0).carry;
    return norm(r.slice(0, j % 20), c).carry;
  }
  function leftHigh(t, j) {
    const r = leftRow(t), rr = r.slice().reverse();
    const c = norm(rr.concat(rr), 0).carry;
    return norm(r.slice(j % 20).reverse(), c).carry;
  }
  const leftHighDigit = (t, j) =>
    (leftRow(t)[j % 20] + leftHigh(t, j + 1)) % 10;
  function partialRaw(t, src, inward) {
    const low = norm(src, leftLow(t, cut(t))).digits;
    const high = norm(src.slice().reverse(), inward).digits.reverse();
    return src.map((_x, i) => low[i] + (clock(t) === 0 ? high[i] :
      i === 0 ? leftHighDigit(t, cut(t) + 19) : high[i - 1]));
  }
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  function partialEdgeB(t, src, dst, inward, raw) {
    // The caller passes the one already computed partialRaw for this same edge.
    const checks = [t < 240, src.length > 0,
      src.every(x => nat(x, 0, 18)), dst.every(x => nat(x, 0, 18)),
      nat(inward, 0, 1),
      norm(src.slice().reverse(), inward).carry === leftHigh(t, cut(t)),
      advance(t) === 1 ?
        raw[0] === leftRow((t + 1) % 240)[cut(t) % 20] && same(raw.slice(1), dst) :
        same(raw, dst)];
    return {checks, value: checks.every(Boolean)};
  }
  function headDomain(t) {
    if (t % 80 === 25) return [6, 8];
    if (t % 80 === 26) return [12, 17];
    if (t % 80 === 27) return [9, 14];
    if (t % 80 === 45) return [4, 9];
    return [leftRow(t)[cut(t) % 20]];
  }
  const headGuard = (t, q) => headDomain(t).includes(q.length ? q[0] : 0);
  const depth = t => 4 - Math.floor((t - 65) / 4);
  assert(headDomain(65).length === 1 && headDomain(65)[0] === 5, "physical initial head5");
  const layers = Array.from({length: 15}, (_v, i) => ({phase: 65 + i,
    depth: depth(65 + i), rows: [], obligations: [], live: null, chosen: null}));
  const maps = layers.map(() => new Map());
  const stats = {entered_states: 0, transition_attempts: 0, partial_edge_rejections: 0,
    target_head_rejections: 0, accepted_edges: 0, classified_states: 0};
  const started = performance.now(), STOP = Symbol("BOUNDED_PHASE65_TO79");
  let stopped = null, forwardComplete = false, classificationComplete = false;
  let active = {stage: "initial_universe", phase: 65, row: 0, inward: null};
  function halt(reason) { stopped = reason; throw STOP; }
  function budget() {
    if (performance.now() - started >= cap.max_elapsed_ms) halt("elapsed_ms");
  }
  function retain(t, q) {
    assert(65 <= t && t <= 79, "no phase outside65..79");
    assert(q.length === depth(t) && q.every(x => nat(x, 0, 18)), "natural prefix depth and bounds");
    assert(headGuard(t, q), "every retained state has its unconditional head guard");
    const m = maps[t - 65], key = q.join(",");
    if (m.has(key)) return m.get(key);
    budget();
    if (stats.entered_states >= cap.max_states) halt("entered_states");
    const index = layers[t - 65].rows.length;
    m.set(key, index); layers[t - 65].rows.push(q); stats.entered_states++;
    return index;
  }

  try {
    // The initial universe is exhaustive, independent of any previously visited20.
    for (let x = 0; x <= 18; x++) for (let y = 0; y <= 18; y++)
      for (let z = 0; z <= 18; z++) retain(65, [5, x, y, z]);
    assert(layers[0].rows.length === 6859, "all19^3 initial prefixes");
    for (let t = 65; t < 79; t++) {
      const layer = layers[t - 65];
      for (let i = 0; i < layer.rows.length; i++) for (let c = 0; c < 2; c++) {
        active = {stage: "forward", phase: t, row: i, inward: c};
        budget();
        if (stats.transition_attempts >= cap.max_transition_attempts) halt("transition_attempts");
        stats.transition_attempts++;
        const q = layer.rows[i], raw = partialRaw(t, q, c), target = raw.slice(advance(t));
        const edge = partialEdgeB(t, q, target, c, raw), guard = headGuard(t + 1, target);
        let j = -1;
        if (!edge.value) stats.partial_edge_rejections++;
        else if (!guard) stats.target_head_rejections++;
        else { j = retain(t + 1, target); stats.accepted_edges++; }
        layer.obligations.push({source_index: i, inward: c, raw, target,
          partial_checks: edge.checks, partial_edge: edge.value,
          target_head_guard: guard, target_index: j});
      }
      assert(layer.obligations.length === 2 * layer.rows.length, "both complete inward-bit obligations");
    }
    forwardComplete = true;
    // Terminal79 is free after its already retained necessary head guard.
    // There is no outgoing79 edge, scalar endpoint test, or lap identification.
    for (let t = 79; t >= 65; t--) {
      const layer = layers[t - 65];
      layer.live = []; layer.chosen = [];
      for (let i = 0; i < layer.rows.length; i++) {
        active = {stage: "backward_classification", phase: t, row: i, inward: null};
        budget();
        let live = t === 79, chosen = -1;
        if (t < 79) for (let c = 0; c < 2; c++) {
          const e = layer.obligations[2 * i + c];
          assert(e.source_index === i && e.inward === c, "exact source/bit index");
          if (e.target_index >= 0 && layers[t + 1 - 65].live[e.target_index]) {
            live = true; if (chosen === -1) chosen = c;
          }
        }
        layer.live.push(live); layer.chosen.push(chosen); stats.classified_states++;
      }
    }
    classificationComplete = true; active = null;
  } catch (error) {
    if (error !== STOP) throw error;
  }

  const roots = [];
  // No interrupted run promotes a missing classification to a negative.
  for (let x = 0; x <= 18; x++) for (let y = 0; y <= 18; y++)
    for (let z = 0; z <= 18; z++) {
      const q = [5, x, y, z], i = (x * 19 + y) * 19 + z;
      const live = classificationComplete ? layers[0].live[i] : null;
      roots.push({prefix: q, feasible: live,
        status: live === null ? "UNKNOWN" : live ? "PREFIX_PATH_EXISTS" : "NO_GUARDED_PREFIX_PATH"});
    }
  const witnesses = [];
  if (classificationComplete) for (let r = 0; r < roots.length; r++) if (roots[r].feasible) {
    let i = r; const path = [];
    for (let t = 65; t <= 79; t++) {
      const layer = layers[t - 65], c = layer.chosen[i];
      assert(layer.live[i] === true, "stored positive witness");
      path.push({phase: t, row: i, prefix: layer.rows[i], inward: t === 79 ? null : c});
      if (t < 79) {
        assert(c === 0 || c === 1, "chosen actual finite bit");
        i = layer.obligations[2 * i + c].target_index;
        assert(i >= 0, "stored positive successor");
      }
    }
    witnesses.push({root_index: r, path});
  }
  const liveRoots = roots.filter(r => r.feasible === true).length;
  const deadRoots = roots.filter(r => r.feasible === false).length;
  return {schema: "p196-terminal65-four-prefix-through79-result-v1",
    status: "COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED", complete: classificationComplete,
    forward_complete: forwardComplete, stopped, active, limits: cap,
    elapsed_ms: performance.now() - started, phase_interval: [65, 79],
    source_phases: [65, 78], consumed_head_sources: [68, 72, 76],
    counts: {initial_universe: 6859, live_roots: liveRoots, dead_roots: deadRoots,
      unknown_roots: 6859 - liveRoots - deadRoots, ...stats},
    roots, layers, witnesses,
    guard: "Unconditional HeadDomains at every retained phase65..79.",
    terminal_qualification: "Phase79 is free after its head guard; no outgoing79 edge or scalar/return endpoint is tested.",
    carry_qualification: "Each partial edge existentially permits both inward bits. Positive prefix paths do not assert a full cap or actual temporal suffix realization.",
    universe_qualification: "All6859 [5,x,y,z] prefixes are classified if complete, not only the20 currently visited phase65 states.",
    old_query_replays: 0, phases_before65_visited: 0, outgoing79_edges: 0,
    closing239_to0_edges: 0, Lean_invocations: 0};
}
