function evaluateSpliceThirdColumn(input) {
  "use strict";
  const need = (ok, message) => { if (!ok) throw new Error(message); };
  const nat = x => Number.isSafeInteger(x) && x >= 0;
  const P = input.parentRows, F = input.clockRows;
  need(Array.isArray(P) && P.length === 305, "exact original parent row count");
  need(Array.isArray(F) && F.length === 304, "exact original clock row count");
  for (let t = 0; t < 305; t++) {
    need(P[t].length === 4 && P[t].every(nat), "parent literal shape");
    need(P[t][0] === t % 304 && P[t][1] <= 18 && P[t][2] <= 18 && P[t][3] <= 1, "parent literal bounds");
  }
  need(JSON.stringify(P[304]) === JSON.stringify(P[0]), "original final duplicate");
  for (let t = 0; t < 304; t++) {
    need(F[t].length === 7 && F[t].every(Array.isArray), "clock record shape");
    need(F[t][0].length === 1 && F[t][0][0] === t, "original phase");
    need(F[t][1].length === 8 && F[t][2].length === 8, "original word length");
    need(F[t].flat().every(nat), "clock natural literals");
    need(F[t][3].length === 2 && F[t][3].every(x => x <= 1), "original binary frame inlets");
    need(F[t][6].length <= 1, "actual original target crop bound");
    need(JSON.stringify(F[t][2]) === JSON.stringify(F[(t + 1) % 304][1]), "same next word");
  }
  const digits = (a, c) => {
    const out = [];
    for (const x of a) { const z = x + c; out.push(z % 10); c = Math.floor(z / 10); }
    return out;
  };
  const exitCarry = (a, c) => {
    for (const x of a) c = Math.floor((x + c) / 10);
    return c;
  };
  const prefixFrame = (t, a, b) => {
    const f = F[t], rev = a.slice().reverse();
    const low = digits(a, f[3][0]);
    const high = (exitCarry(rev, b) === 0 ? f[4] : f[5]).concat(digits(rev, b).reverse());
    const n = Math.min(low.length, high.length), out = [];
    for (let i = 0; i < n; i++) out.push(low[i] + high[i]);
    return out;
  };
  const equal = (a, b) => a.length === b.length && a.every((x, i) => x === b[i]);
  const states = [];
  for (let t = 0; t < 304; t++) {
    const layer = [];
    for (let e = 0; e < 19; e++) {
      const code = 19 * P[t][3] + e;
      layer.push({fiber:e, third:Math.floor(code / 2), inlet:code % 2});
    }
    states.push(layer);
  }
  // New third-column edges only. The accepted original two-column predicate is not rerun.
  const adjacency = [], layerEdgeCounts = [];
  let comparisons = 0, normalizations = 0, edgeCount = 0;
  for (let t = 0; t < 304; t++) {
    const n = (t + 1) % 304, layer = [], r = P[t], q = P[n];
    for (let e = 0; e < 19; e++) {
      const u = states[t][e];
      const raw = prefixFrame(t, F[t][1].concat([r[1], r[2], u.third]), u.inlet);
      normalizations++;
      const next = [];
      for (let f = 0; f < 19; f++) {
        const v = states[n][f];
        const wanted = F[t][6].concat(F[t][2], [q[1], q[2], v.third]).slice(0, 11);
        comparisons++;
        if (equal(raw, wanted)) next.push(f);
      }
      edgeCount += next.length;
      layer.push(next);
    }
    layerEdgeCounts.push(layer.reduce((s, a) => s + a.length, 0));
    adjacency.push(layer);
  }
  need(normalizations === 5776 && comparisons === 109744, "fixed new-extension work bound");
  const advance = (phase, front) => {
    const found = new Set();
    for (const e of front) for (const f of adjacency[phase][e]) found.add(f);
    return [...found].sort((a,b) => a-b);
  };
  // A finite empty frontier disproves extension even without requiring a return.
  const frontiers = (phase, initial, maxEdges) => {
    let front = initial.slice(), t = phase;
    const result = [{edges:0,phase:t,fibers:front.slice()}];
    for (let step = 1; step <= maxEdges && front.length; step++) {
      front = advance(t, front); t = (t + 1) % 304;
      result.push({edges:step,phase:t,fibers:front.slice()});
    }
    return {initial_phase:phase,max_edges:maxEdges,empty:front.length === 0,frontiers:result};
  };
  // Reachability in the full 304-layer graph handles every positive 304*k period.
  const start = 1 * 19 + 6;
  const visited = new Uint8Array(5776), predecessor = new Int32Array(5776);
  predecessor.fill(-1); visited[start] = 1;
  const queue = [start]; let backEdge = null;
  for (let head = 0; head < queue.length; head++) {
    const u = queue[head], t = Math.floor(u / 19), e = u % 19;
    for (const f of adjacency[t][e]) {
      const v = ((t + 1) % 304) * 19 + f;
      if (v === start && backEdge === null) backEdge = u;
      if (!visited[v]) { visited[v] = 1; predecessor[v] = u; queue.push(v); }
    }
  }
  let cycle = null;
  if (backEdge !== null) {
    const reverse = [backEdge]; let u = backEdge;
    while (u !== start) { u = predecessor[u]; need(u >= 0, "cycle path predecessor"); reverse.push(u); }
    cycle = reverse.reverse().concat([start]);
    need((cycle.length - 1) % 304 === 0, "full physical-clock period");
  }
  return {
    schema:"e8-single-splice-third-column-extension-discovery-v1",
    status:"COMPUTATIONAL_SOURCE_EVIDENCE_NOT_LEAN_ACCEPTANCE",
    scope:{parent:"exact accepted spliceWalk",clock_phases:304,original_seam_retained:true,
      fibers_per_phase:19,states:5776,new_prefix_normalizations:normalizations,
      candidate_edge_comparisons:comparisons,edges:edgeCount,global_census:false},
    target:{phase:1,fiber:6,third:states[1][6].third,inlet:states[1][6].inlet,
      origin:"third-column projection of depth-four [10,7,12,13], inlet1"},
    initial_all_fibers:frontiers(0,Array.from({length:19},(_,i)=>i),304),
    selected_witness_frontiers:frontiers(1,[6],304),
    periodic_reachability:{start_vertex:start,reachable_vertices:queue,
      return_path_found:cycle !== null,cycle_vertices:cycle,
      period:cycle === null ? null : cycle.length - 1,
      positive_304_multiple:cycle === null ? null : (cycle.length - 1)/304},
    layer_edge_counts:layerEdgeCounts,
    adjacency
  };
}