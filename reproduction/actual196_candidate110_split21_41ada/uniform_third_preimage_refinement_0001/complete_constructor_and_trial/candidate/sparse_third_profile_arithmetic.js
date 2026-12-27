function sparseThirdProfileArithmeticHornStep(data, refinement, profile, third, baseBadModes, badMasks, previous, budget) {
  const baseTransitions = refinement.new_partition.transitions;
  const baseCoordinates = refinement.new_partition.state_coordinates;
  const profileTransitions = profile.profile_transitions;
  const P = profile.saved_profile_states, Q = third.quotient_states;
  const oldOf = q => Math.floor(q / Q), thirdOf = q => q % Q;
  const baseOf = q => Math.floor(oldOf(q) / (P * 11));
  const profileOf = q => Math.floor(oldOf(q) / 11) % P;
  const coords = q => baseCoordinates[baseOf(q)];
  const step = (q, symbol) => {
    const a = baseOf(q), g = profileOf(q), charge = oldOf(q) % 11, parity = baseCoordinates[a][2];
    const nextCharge = parity === 0 ? (charge + symbol) % 11 : (charge + 11 - symbol % 11) % 11;
    const nextOld = (baseTransitions[a][symbol] * P + profileTransitions[g][symbol]) * 11 + nextCharge;
    return nextOld * Q + third.transitions[thirdOf(q)][symbol];
  };
  const N = baseTransitions.length * P * 11 * Q, K = 11, slotCount = N * K;
  if (baseTransitions.length !== refinement.new_partition.states || baseTransitions.length !== 994 ||
      profileTransitions.length !== P || P !== 493 || Q !== 5817 ||
      third.status !== "COMPUTATIONAL_STABLE_OUTPUT_MASK_QUOTIENT" || third.initial !== 0 ||
      third.transitions.length !== Q || third.terminal_masks.length !== Q) throw Error("Exact complete depth-three refinement required");
  if (!Number.isSafeInteger(N) || !Number.isSafeInteger(slotCount)) throw Error("Unsafe individual state or slot");
  if (!Number.isSafeInteger(budget.maxActions) || budget.maxActions < 1 ||
      !Number.isSafeInteger(budget.maxNewNodes) || budget.maxNewNodes < 1) throw Error("Positive bounded quotas required");
  const arrays = ["queue", "parent", "parentEdge", "implications", "forced", "forceParent", "forceEdge"];
  const encode = (t, a, b) => t + "," + a + "," + b;
  const decode = id => { const [t,a,b] = id.split(",").map(Number); return {t,a,b}; };
  const slot = c => c === null ? 0 : c / 2 + 1;
  const center = s => s === 0 ? null : 2 * (s - 1);
  const originalBadMask = q => badMasks[baseBadModes[coords(q)[0]]];
  const unitMask = q => refinement.unit_terminal_masks[coords(q)[1]];
  const forbiddenMask = q => originalBadMask(q) | (2047 ^ unitMask(q));
  const seedSlot = step(0, 7) * K + slot(18);
  const s = previous || {
    schema: "sparse-third-profile-Horn-frontier-v1", states: N, seedSlot,
    status: "RUNNING", productCursor: 0, productPhase: "terminals", productSubcursor: 0,
    forceCursor: 0, forceSubcursor: 0, edgesTraversed: 0, terminalOccurrences: 0,
    hornTraversals: 0, batches: 0, totalActions: 0, contradiction: null,
    queue: [encode(0, 0, 0), encode(1, 0, 0)], parent: [-1, -1], parentEdge: [-1, -1],
    implications: [], forced: [seedSlot], forceParent: [-1], forceEdge: [-1]
  };
  if (s.schema !== "sparse-third-profile-Horn-frontier-v1" || s.states !== N || s.seedSlot !== seedSlot) throw Error("Wrong frontier");
  if (s.status !== "RUNNING") throw Error("Closed frontier cannot be replayed");
  const before = Object.fromEntries(arrays.map(k => [k, previous ? s[k].length : 0]));
  const startingCounts = { productNodes: s.queue.length, edges: s.edgesTraversed, terminals: s.terminalOccurrences,
    implications: s.implications.length, forced: s.forced.length, horn: s.hornTraversals, actions: s.totalActions };
  const bySource = Array.from({length:data.states.length}, () => []);
  const termsBySource = Array.from({length:data.states.length}, () => []);
  data.edges.forEach((e, i) => bySource[e.source].push(i));
  data.terminalRows.forEach((r, i) => termsBySource[r.source].push(i));
  // Rebuild only indices of saved data. Old product edges and terminals are never revisited.
  const nodeIndex = new Map(s.queue.map((key, i) => [key, i]));
  const implicationIndex = new Map(s.implications.map((e, i) => [e.from + "|" + e.to, i]));
  const successors = new Map();
  s.implications.forEach((e, i) => { if (!successors.has(e.from)) successors.set(e.from, []); successors.get(e.from).push(i); });
  const forcedIndex = new Map(s.forced.map((key, i) => [key, i]));
  let actions = 0;
  function force(target, fromIndex, implication) {
    if (forcedIndex.has(target)) return;
    const i = s.forced.length;
    forcedIndex.set(target, i); s.forced.push(target); s.forceParent.push(fromIndex); s.forceEdge.push(implication);
    const q = Math.floor(target / K), c = target % K;
    if ((forbiddenMask(q) & (1 << c)) !== 0) {
      s.status = "REJECTED_BY_FINITE_SEEDED_HORN_WITNESS";
      s.contradiction = { forcedIndex: i, slot: target, state: q, center: center(c),
        badMode: baseBadModes[coords(q)[0]], forbiddenMask: forbiddenMask(q),
        directBad: (originalBadMask(q) & (1 << c)) !== 0,
        violatesUnitGuard: (unitMask(q) & (1 << c)) === 0,
        pairResidue: coords(q)[1], pairParity: coords(q)[2], alternatingCharge: oldOf(q) % 11, thirdProfile: thirdOf(q), thirdMask: third.terminal_masks[thirdOf(q)] };
    }
  }
  if (!previous && (forbiddenMask(Math.floor(seedSlot / K)) & (1 << (seedSlot % K))) !== 0) {
    s.status = "REJECTED_BY_FINITE_SEEDED_HORN_WITNESS";
    s.contradiction = { forcedIndex: 0, slot: seedSlot, state: Math.floor(seedSlot / K),
      center: 18, badMode: baseBadModes[coords(Math.floor(seedSlot / K))[0]], forbiddenMask: forbiddenMask(Math.floor(seedSlot / K)),
      directBad: (originalBadMask(Math.floor(seedSlot / K)) & (1 << (seedSlot % K))) !== 0,
      violatesUnitGuard: (unitMask(Math.floor(seedSlot / K)) & (1 << (seedSlot % K))) === 0,
      pairResidue: coords(Math.floor(seedSlot / K))[1], pairParity: coords(Math.floor(seedSlot / K))[2], alternatingCharge: oldOf(Math.floor(seedSlot / K)) % 11, thirdProfile: thirdOf(Math.floor(seedSlot / K)) };
  }
  while (s.status === "RUNNING" && actions < budget.maxActions &&
      s.queue.length - startingCounts.productNodes < budget.maxNewNodes) {
    if (s.forceCursor < s.forced.length) {
      const outgoing = successors.get(s.forced[s.forceCursor]) || [];
      if (s.forceSubcursor >= outgoing.length) { s.forceCursor++; s.forceSubcursor = 0; continue; }
      const ei = outgoing[s.forceSubcursor++], e = s.implications[ei];
      s.hornTraversals++; actions++;
      force(e.to, s.forceCursor, ei);
      continue;
    }
    if (s.productCursor >= s.queue.length) { s.status = "COMPLETE_NO_FORCED_BAD_SLOT"; break; }
    const i = s.productCursor, v = decode(s.queue[i]);
    if (s.productPhase === "terminals") {
      const list = termsBySource[v.t];
      if (s.productSubcursor >= list.length) { s.productPhase = "edges"; s.productSubcursor = 0; continue; }
      const ti = list[s.productSubcursor++], r = data.terminalRows[ti];
      s.terminalOccurrences++; actions++;
      const outputState = r.extra === null ? v.b : step(v.b, r.extra);
      const from = v.a * K + slot(r.center), to = outputState * K + slot(r.outputCenter);
      const key = from + "|" + to;
      if (!implicationIndex.has(key)) {
        const ei = s.implications.length;
        implicationIndex.set(key, ei); s.implications.push({from, to, productIndex: i, terminalIndex: ti});
        if (!successors.has(from)) successors.set(from, []);
        successors.get(from).push(ei);
        // Every pending forced slot is drained before a product action. This new edge is processed exactly once.
        if (forcedIndex.has(from)) { s.hornTraversals++; force(to, forcedIndex.get(from), ei); }
      }
    } else {
      const list = bySource[v.t];
      if (s.productSubcursor >= list.length) { s.productCursor++; s.productPhase = "terminals"; s.productSubcursor = 0; continue; }
      const ei = list[s.productSubcursor++], e = data.edges[ei];
      s.edgesTraversed++; actions++;
      const key = encode(e.target, step(v.a, e.input), step(v.b, e.output));
      if (!nodeIndex.has(key)) {
        nodeIndex.set(key, s.queue.length); s.queue.push(key); s.parent.push(i); s.parentEdge.push(ei);
      }
    }
  }
  s.batches++; s.totalActions += actions;
  function concrete(e) {
    let i = e.productIndex; const path = [];
    while (s.parent[i] !== -1) { path.push(s.parentEdge[i]); i = s.parent[i]; }
    path.reverse();
    const terminal = data.terminalRows[e.terminalIndex];
    return { ...e, initialPhysicalState: decode(s.queue[i]).t, physicalEdgeIndices: path,
      physicalTerminal: terminal,
      input: {pairs:path.map(j => data.edges[j].input), center:terminal.center},
      output: {pairs:path.map(j => data.edges[j].output).concat(terminal.extra === null ? [] : [terminal.extra]), center:terminal.outputCenter},
      fromState:Math.floor(e.from / K), toState:Math.floor(e.to / K) };
  }
  let witness = null;
  if (s.contradiction) {
    const chain = []; let i = s.contradiction.forcedIndex;
    while (s.forceParent[i] !== -1) { chain.push(concrete(s.implications[s.forceEdge[i]])); i = s.forceParent[i]; }
    chain.reverse();
    let previousWord = {pairs:[7],center:18}; const aliasLinks = [];
    chain.forEach((e, j) => {
      if (JSON.stringify(previousWord) !== JSON.stringify(e.input))
        aliasLinks.push({beforeImplication:j, acceptedWord:previousWord, physicalInput:e.input, commonState:e.fromState, commonCenter:e.input.center});
      previousWord = e.output;
    });
    witness = { ...s.contradiction, chain, aliasLinks, terminalWord:previousWord,
      globallyShortest:false, physicalSeedTrajectory:aliasLinks.length === 0,
      statement:"Finite contradiction against a recorded direct-Bad or unit-residue constraint in this new quotient. Alias links are not physical steps. This does not resolve P196." };
  }
  const header = Object.fromEntries(Object.entries(s).filter(([k]) => !arrays.includes(k)));
  const delta = { schema:"sparse-third-profile-Horn-append-checkpoint-v1", baseLengths:before,
    append:Object.fromEntries(arrays.map(k => [k,s[k].slice(before[k])])), header };
  const summary = { status:s.status, states:N, implicitProduct:true, coordinate:"saved994 residue/parity state, saved493 two-step profile, alternating charge11, complete5817 depth-three quotient", batch:s.batches, actions,
    newProductNodes:s.queue.length-startingCounts.productNodes, newEdges:s.edgesTraversed-startingCounts.edges,
    newTerminalOccurrences:s.terminalOccurrences-startingCounts.terminals, newImplications:s.implications.length-startingCounts.implications,
    newForcedSlots:s.forced.length-startingCounts.forced, newHornTraversals:s.hornTraversals-startingCounts.horn,
    cumulative:{productNodes:s.queue.length, productCursor:s.productCursor, productPhase:s.productPhase, productSubcursor:s.productSubcursor,
      edges:s.edgesTraversed,terminalOccurrences:s.terminalOccurrences,implications:s.implications.length,
      forcedSlots:s.forced.length,hornTraversals:s.hornTraversals,totalActions:s.totalActions},
    witness, full_kernel_acceptance:false, P196:"UNRESOLVED" };
  return {state:s,delta,summary};
}