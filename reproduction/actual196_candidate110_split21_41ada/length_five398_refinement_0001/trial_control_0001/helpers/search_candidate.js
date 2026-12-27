function sparseLengthFive398FairHornStep(data, refinement, profile, third, baseBadModes, badMasks, previous, budget, accepted, trie, memory, tupleSlots) {
  if (accepted?.schema !== "p196.retained_certificate.tuple_coordinate_analysis.v1" || trie?.schema !== "p196.certified_positive_prefix_trie.v1" || trie.trieStates !== 26 || memory?.schema !== "p196.length_five398_candidate.v1") throw Error("Exact trie, persistent register, and certificate coordinates required");
  const baseTransitions = refinement.new_partition.transitions;
  const baseCoordinates = refinement.new_partition.state_coordinates;
  const profileTransitions = profile.profile_transitions;
  const P = profile.saved_profile_states, Q = third.quotient_states;
  const T = trie.trieStates;
  const checkedState = q => {
    if (!Number.isSafeInteger(q) || q < 0 || q >= N) throw Error("Invalid exact current state");
    return q;
  };
  const inheritedState = q => Math.floor(q / 5);
  const lengthFive = q => q % 5;
  const focusedOf = q => Math.floor(inheritedState(q) / 32);
  const suffixOf = q => inheritedState(q) % 32;
  const registerOf = q => Math.floor(focusedOf(q) / 3);
  const lengthClock = q => focusedOf(q) % 3;
  const trieOf = q => Math.floor(registerOf(q) / 398);
  const prefixTag = q => registerOf(q) % 398;
  const project = q => { const t = trieOf(q); return t < T ? trie.baseRuns[t] : t - T; };
  const oldOf = q => Math.floor(project(q) / Q), thirdOf = q => project(q) % Q;
  const baseOf = q => Math.floor(oldOf(q) / (P * 11));
  const profileOf = q => Math.floor(oldOf(q) / 11) % P;
  const coords = q => baseCoordinates[baseOf(q)];
  const step = (q, symbol) => {
    checkedState(q);
    if (!Number.isInteger(symbol) || symbol < 0 || symbol >= 19) throw Error("Pair label outside exact alphabet");
    const t = trieOf(q);
    let nextTrie;
    if (t < T && trie.children[t][symbol] !== null) nextTrie = trie.children[t][symbol];
    else {
      const a = baseOf(q), g = profileOf(q), charge = oldOf(q) % 11, parity = baseCoordinates[a][2];
      const nextCharge = parity === 0 ? (charge + symbol) % 11 : (charge + 11 - symbol % 11) % 11;
      const nextOld = (baseTransitions[a][symbol] * P + profileTransitions[g][symbol]) * 11 + nextCharge;
      nextTrie = T + nextOld * Q + third.transitions[thirdOf(q)][symbol];
    }
    const tag = prefixTag(q);
    const nextTag = tag === 184 && symbol === 14 ? 386 :
      tag === 347 && symbol === 13 ? 385 :
      tag === 180 ? (symbol === 4 ? 387 : 388) :
      tag === 144 ? (symbol === 3 ? 389 : 390) :
      tag === 340 ? (symbol === 4 ? 391 : 392) :
      tag === 267 ? (symbol === 11 ? 394 : 395) :
      tag === 100 ? (symbol === 7 ? 396 : 397) :
      tag === 391 ? (symbol === 9 ? 393 : 392) :
      tag === 0 ? 1 + symbol :
      tag < 20 ? 20 + (tag - 1) * 19 + symbol :
      tag === 184 ? (symbol === 5 || symbol === 8 ? 382 : 381) :
      tag === 347 ? (symbol === 10 ? 384 : 383) : tag;
    const nextFocused = 3 * (398 * nextTrie + nextTag) + (lengthClock(q) + 1) % 3;
    if (!Number.isSafeInteger(nextFocused) || nextFocused < 0 || nextFocused >= memory.inheritedFocusedCapacity)
      throw Error("Invalid exact inherited coordinate");
    const nextOldState = 32 * nextFocused + (8 * (suffixOf(q) % 4) + symbol % 8);
    return checkedState(5 * nextOldState + (lengthFive(q) + 1) % 5);
  };
  const N = 5 * 32 * 3 * 398 * (baseTransitions.length * P * 11 * Q + T), K = 11;
  if (!Number.isSafeInteger(N) || N !== 5990310891379200) throw Error("Unsafe or unexpected current state capacity");
  const slotCountDecimal = (BigInt(N) * BigInt(K)).toString();
  if (tupleSlots?.schema !== "p196.state_center_tuple_codec.v1" || tupleSlots.states !== N ||
      tupleSlots.centers !== K || memory.slotCountDecimal !== slotCountDecimal)
    throw Error("Exact tuple-slot codec and decimal capacity required");
  const makeSlot = tupleSlots.make;
  const slotState = key => tupleSlots.read(key).state;
  const slotCenter = key => tupleSlots.read(key).centerSlot;
  if (N !== memory.states || memory.inheritedStateCapacity !== 1198062178275840 || memory.extraLengthModulus !== 5 || memory.inheritedFocusedCapacity * 32 * 5 !== N || memory.inheritedRegisterCapacity !== 398 * trie.states || memory.initial !== 0) throw Error("Length-register capacity or initial-state mismatch");
  if (baseTransitions.length !== refinement.new_partition.states || baseTransitions.length !== 994 ||
      profileTransitions.length !== P || P !== 493 || Q !== 5817 ||
      third.status !== "COMPUTATIONAL_STABLE_OUTPUT_MASK_QUOTIENT" || third.initial !== 0 ||
      third.transitions.length !== Q || third.terminal_masks.length !== Q) throw Error("Exact complete depth-three refinement required");
  if (memory.encoding?.individual_slot_Number_safe !== false) throw Error("Current slots must not be packed Numbers");
  if (!Number.isSafeInteger(budget.maxActions) || budget.maxActions < 1 ||
      !Number.isSafeInteger(budget.maxNewNodes) || budget.maxNewNodes < 1) throw Error("Positive bounded quotas required");
  const arrays = ["queue", "parent", "parentEdge", "implications", "forced", "forceParent", "forceEdge"];
  if (budget.maxActions > Number.MAX_SAFE_INTEGER - budget.maxNewNodes - 2) throw Error("Unsafe batch counter allowance");
  const allowance = budget.maxActions + budget.maxNewNodes + 2;
  const safeBefore = Number.MAX_SAFE_INTEGER - allowance;
  if (previous) {
    for (const key of ["productCursor","productSubcursor","forceCursor","forceSubcursor","edgesTraversed","terminalOccurrences","hornTraversals","batches","totalActions"]) {
      if (!Number.isSafeInteger(previous[key]) || previous[key] < 0 || previous[key] > safeBefore) throw Error("Unsafe retained counter " + key);
    }
    for (const key of arrays) if (previous[key].length > safeBefore) throw Error("Unsafe retained array count " + key);
  }
  const encode = (t, a, b) => {
    if (!Number.isSafeInteger(t) || t < 0 || t >= data.states.length) throw Error("Invalid physical-state component");
    return t + "," + checkedState(a) + "," + checkedState(b);
  };
  const decode = id => {
    const values = id.split(",").map(Number);
    if (values.length !== 3 || encode(...values) !== id) throw Error("Noncanonical product tuple");
    const [t,a,b] = values; return {t,a,b};
  };
  const slot = c => {
    if (c === null) return 0;
    if (!Number.isInteger(c) || c < 0 || c > 18 || c % 2 !== 0) throw Error("Invalid center label");
    return c / 2 + 1;
  };
  const center = s => s === 0 ? null : 2 * (s - 1);
  const originalBadMask = q => badMasks[baseBadModes[coords(q)[0]]];
  const unitMask = q => refinement.unit_terminal_masks[coords(q)[1]];
  const retainedMasks = new Map(), retainedBySlot = new Map();
  accepted.negatives.forEach((r,i) => {
    if (r.slotKey !== makeSlot(r.state,r.terminalSlot) || r.slot?.state !== r.state ||
        r.slot?.centerSlot !== r.terminalSlot) throw Error("Retained negative tuple coordinate shape");
    retainedMasks.set(r.state, (retainedMasks.get(r.state) || 0) | (1 << r.terminalSlot));
    if (!retainedBySlot.has(r.slotKey)) retainedBySlot.set(r.slotKey, []);
    retainedBySlot.get(r.slotKey).push(i);
  });
  const forbiddenMask = q => originalBadMask(q) | (2047 ^ unitMask(q)) | (retainedMasks.get(q) || 0);
  const seedSlot = makeSlot(step(0, 7), slot(18));
  const s = previous || {
    schema: "sparse-length-five398-tuple-Horn-frontier-v1", states: N, seedSlot, slotEncoding:"state,centerSlot", slotCountDecimal,
    status: "RUNNING", productCursor: 0, productPhase: "terminals", productSubcursor: 0,
    forceCursor: 0, forceSubcursor: 0, edgesTraversed: 0, terminalOccurrences: 0,
    hornTraversals: 0, batches: 0, totalActions: 0, contradiction: null,
    queue: [encode(0, 0, 0), encode(1, 0, 0)], parent: [-1, -1], parentEdge: [-1, -1],
    implications: [], forced: [seedSlot], forceParent: [-1], forceEdge: [-1]
  };
  if (s.schema !== "sparse-length-five398-tuple-Horn-frontier-v1" || s.states !== N || s.seedSlot !== seedSlot || s.slotEncoding !== "state,centerSlot" || s.slotCountDecimal !== slotCountDecimal) throw Error("Wrong frontier");
  if (s.status !== "RUNNING") throw Error("Closed frontier cannot be replayed");
  const upgradingPriority = !s.priorityScan;
  if (upgradingPriority) {
    if (previous && !s.certificateAcceleration) throw Error("Saved new-candidate frontier requires its certificate binding");
    s.priorityScan = { sequentialCursor:s.productCursor, completed:[], pending:[], pendingCursor:0, priorityStates:[],
      prefixesAreNotAccepted:true, upgradedAfterBatch:s.batches };
  }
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
  const scan=s.priorityScan, completed=new Set(scan.completed), priorityStates=new Set(scan.priorityStates);
  if (scan.prioritySinceLinear === undefined) scan.prioritySinceLinear = 0;
  scan.fairness = "AT_MOST_16_OUT_OF_ORDER_COMPLETIONS_BEFORE_LINEAR";
  const pendingIndex=new Set(scan.pending.slice(scan.pendingCursor)), inputIndex=new Map();
  s.queue.forEach((key,i)=>{const q=decode(key).a;if(!inputIndex.has(q))inputIndex.set(q,[]);inputIndex.get(q).push(i);});
  function enqueuePriority(i){
    if(i<s.productCursor && i<scan.sequentialCursor)return;
    if(i===s.productCursor||i<scan.sequentialCursor||completed.has(i)||pendingIndex.has(i))return;
    pendingIndex.add(i);scan.pending.push(i);
  }
  function prioritizeState(q){
    if(priorityStates.has(q))return;
    priorityStates.add(q);scan.priorityStates.push(q);
    for(const i of inputIndex.get(q)||[])enqueuePriority(i);
  }
  function prioritizeWord(w){
    let q=0;prioritizeState(q);
    for(const a of w.pairs){q=step(q,a);prioritizeState(q);}
  }
  function prioritizeImplicationOutput(ei){
    const e=s.implications[ei],indices=[];let i=e.productIndex;
    while(i!==-1){indices.push(i);i=s.parent[i];}
    indices.reverse();
    for(const j of indices)prioritizeState(decode(s.queue[j]).b);
    prioritizeState(slotState(e.to));
  }
  function finishCurrentNode(){
    const i=s.productCursor;
    if(i<scan.sequentialCursor||completed.has(i))throw Error("A completed product node would be replayed");
    if(i===scan.sequentialCursor){
      scan.prioritySinceLinear=0;
      scan.sequentialCursor++;
      while(completed.has(scan.sequentialCursor)){completed.delete(scan.sequentialCursor);scan.sequentialCursor++;}
    }else {completed.add(i);scan.prioritySinceLinear++;}
    if(scan.prioritySinceLinear>=16 && scan.sequentialCursor<s.queue.length){
      s.productCursor=scan.sequentialCursor;s.productPhase="terminals";s.productSubcursor=0;
      return;
    }
    while(scan.pendingCursor<scan.pending.length){
      const j=scan.pending[scan.pendingCursor++];pendingIndex.delete(j);
      if(j<scan.sequentialCursor||completed.has(j))continue;
      s.productCursor=j;s.productPhase="terminals";s.productSubcursor=0;return;
    }
    s.productCursor=scan.sequentialCursor;s.productPhase="terminals";s.productSubcursor=0;
  }
  if(upgradingPriority){
    for(const r of accepted.positives)prioritizeWord(r.word);
    for(const ei of s.forceEdge)if(ei>=0)prioritizeImplicationOutput(ei);
  }
  let actions = 0;
  function force(target, fromIndex, implication) {
    if (forcedIndex.has(target)) return;
    const i = s.forced.length;
    forcedIndex.set(target, i); s.forced.push(target); s.forceParent.push(fromIndex); s.forceEdge.push(implication);
    if(implication>=0)prioritizeImplicationOutput(implication);
    const q = slotState(target), c = slotCenter(target);
    if ((forbiddenMask(q) & (1 << c)) !== 0) {
      s.status = "REJECTED_BY_FINITE_SEEDED_HORN_WITNESS";
      s.contradiction = { forcedIndex: i, slot: target, slotComponents:tupleSlots.read(target), state: q, center: center(c),
        badMode: baseBadModes[coords(q)[0]], forbiddenMask: forbiddenMask(q),
        directBad: (originalBadMask(q) & (1 << c)) !== 0,
        violatesUnitGuard: (unitMask(q) & (1 << c)) === 0,
        rollingSuffixTag: suffixOf(q), lengthResidue: lengthClock(q), lengthResidue5: lengthFive(q), inherited398State: inheritedState(q), prefixTag: prefixTag(q), trieState: trieOf(q), pairResidue: coords(q)[1], pairParity: coords(q)[2], alternatingCharge: oldOf(q) % 11, thirdProfile: thirdOf(q), thirdMask: third.terminal_masks[thirdOf(q)], retainedNegativeIndices: retainedBySlot.get(target) || [] };
    }
  }
  if (!previous && (forbiddenMask(slotState(seedSlot)) & (1 << (slotCenter(seedSlot)))) !== 0) {
    s.status = "REJECTED_BY_FINITE_SEEDED_HORN_WITNESS";
    s.contradiction = { forcedIndex: 0, slot: seedSlot, slotComponents:tupleSlots.read(seedSlot), state: slotState(seedSlot),
      center: 18, badMode: baseBadModes[coords(slotState(seedSlot))[0]], forbiddenMask: forbiddenMask(slotState(seedSlot)),
      directBad: (originalBadMask(slotState(seedSlot)) & (1 << (slotCenter(seedSlot)))) !== 0,
      violatesUnitGuard: (unitMask(slotState(seedSlot)) & (1 << (slotCenter(seedSlot)))) === 0,
      lengthResidue5: lengthFive(slotState(seedSlot)), inherited398State: inheritedState(slotState(seedSlot)), pairResidue: coords(slotState(seedSlot))[1], pairParity: coords(slotState(seedSlot))[2], alternatingCharge: oldOf(slotState(seedSlot)) % 11, thirdProfile: thirdOf(slotState(seedSlot)) };
  }
  if (!s.certificateAcceleration) {
    if (s.batches !== accepted.existing_frontier_batches || accepted.current_forced_negative.length !== 0) throw Error("Accepted-coordinate snapshot mismatch");
    s.certificateAcceleration = { source: "TwentyStateLowerBound accepted current certificate", positiveRoots: {},
      positiveCount: accepted.positives.length, negativeCount: accepted.negatives.length, appliedAfterBatch: s.batches };
    for (let pi = 0; pi < accepted.positives.length; pi++) {
      const r = accepted.positives[pi];
      if (r.slotKey !== makeSlot(r.state,r.terminalSlot) || r.slot?.state !== r.state ||
          r.slot?.centerSlot !== r.terminalSlot) throw Error("Retained positive tuple coordinate shape");
      if (forcedIndex.has(r.slotKey)) continue;
      const fi = s.forced.length;
      s.certificateAcceleration.positiveRoots[fi] = { positiveIndex: pi, word: r.word };
      force(r.slotKey, -1, -1);
      if (s.status !== "RUNNING") break;
    }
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
      const from = makeSlot(v.a,slot(r.center)), to = makeSlot(outputState,slot(r.outputCenter));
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
      if (s.productSubcursor >= list.length) { finishCurrentNode(); continue; }
      const ei = list[s.productSubcursor++], e = data.edges[ei];
      s.edgesTraversed++; actions++;
      const key = encode(e.target, step(v.a, e.input), step(v.b, e.output));
      if (!nodeIndex.has(key)) {
        const ni=s.queue.length;
        nodeIndex.set(key, ni); s.queue.push(key); s.parent.push(i); s.parentEdge.push(ei);
        const inputState=decode(key).a;
        if(!inputIndex.has(inputState))inputIndex.set(inputState,[]);
        inputIndex.get(inputState).push(ni);
        if(priorityStates.has(inputState))enqueuePriority(ni);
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
      fromState:slotState(e.from), toState:slotState(e.to) };
  }
  let witness = null;
  if (s.contradiction) {
    const chain = []; let i = s.contradiction.forcedIndex;
    while (s.forceParent[i] !== -1) { chain.push(concrete(s.implications[s.forceEdge[i]])); i = s.forceParent[i]; }
    chain.reverse();
    const suppliedRoot = s.certificateAcceleration?.positiveRoots[i] || null;
    const rootWord = suppliedRoot ? suppliedRoot.word : {pairs:[7],center:18};
    let previousWord = rootWord; const aliasLinks = [];
    chain.forEach((e, j) => {
      if (JSON.stringify(previousWord) !== JSON.stringify(e.input))
        aliasLinks.push({beforeImplication:j, acceptedWord:previousWord, physicalInput:e.input, commonState:e.fromState, commonCenter:e.input.center});
      previousWord = e.output;
    });
    const retainedNegativeIndex = (s.contradiction.retainedNegativeIndices || [])[0];
    const retainedNegativeWord = retainedNegativeIndex === undefined ? null : accepted.negatives[retainedNegativeIndex].word;
    if (retainedNegativeWord && JSON.stringify(previousWord) !== JSON.stringify(retainedNegativeWord))
      aliasLinks.push({beforeImplication:chain.length, phase:"retained-negative-endpoint", acceptedWord:previousWord,
        physicalInput:retainedNegativeWord, commonState:s.contradiction.state, commonCenter:s.contradiction.center});
    witness = { ...s.contradiction, chain, aliasLinks, terminalWord:previousWord, rootWord,
      acceptedSeedPrefix:suppliedRoot ? accepted.positives.slice(0,suppliedRoot.positiveIndex+1).map(r=>r.word) : null,
      retainedNegativeIndex:retainedNegativeIndex ?? null, retainedNegativeWord,
      globallyShortest:false, physicalSeedTrajectory:aliasLinks.length === 0,
      statement:"Finite contradiction against a direct-Bad, unit-residue, or retained accepted negative-word constraint in this current quotient. An accepted seed prefix is supplied only by the previously checked certificate. Alias links are not physical steps. This does not resolve P196." };
  }
  scan.completed=Array.from(completed).sort((a,b)=>a-b);
  scan.pending=scan.pending.slice(scan.pendingCursor);scan.pendingCursor=0;
  const header = Object.fromEntries(Object.entries(s).filter(([k]) => !arrays.includes(k)));
  const delta = { schema:"sparse-length-five398-tuple-Horn-append-checkpoint-v1", baseLengths:before,
    append:Object.fromEntries(arrays.map(k => [k,s[k].slice(before[k])])), header };
  const summary = { status:s.status, states:N, slotCountDecimal, Number_slot_packing:false, implicitProduct:true, coordinate:"Extra length modulo5 product retaining the entire current398 coordinate: suffix32, selective398 prefix colors, length modulo3, exact26-prefix trie, saved994/saved493/charge11/5817 fallback", batch:s.batches, actions,
    priorityScheduling:true, fairness:scan.fairness, prioritySinceLinear:scan.prioritySinceLinear, linearFrontier:scan.sequentialCursor, completedOutOfOrder:scan.completed.length,
    priorityStateCount:scan.priorityStates.length, priorityPending:scan.pending.length, prefixesNotPromoted:true,
    newProductNodes:s.queue.length-startingCounts.productNodes, newEdges:s.edgesTraversed-startingCounts.edges,
    newTerminalOccurrences:s.terminalOccurrences-startingCounts.terminals, newImplications:s.implications.length-startingCounts.implications,
    newForcedSlots:s.forced.length-startingCounts.forced, newHornTraversals:s.hornTraversals-startingCounts.horn,
    cumulative:{productNodes:s.queue.length, productCursor:s.productCursor, productPhase:s.productPhase, productSubcursor:s.productSubcursor,
      edges:s.edgesTraversed,terminalOccurrences:s.terminalOccurrences,implications:s.implications.length,
      forcedSlots:s.forced.length,hornTraversals:s.hornTraversals,totalActions:s.totalActions},
    witness, full_kernel_acceptance:false, P196:"UNRESOLVED" };
  return {state:s,delta,summary};
}