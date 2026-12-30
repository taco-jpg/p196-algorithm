function classifyMovingScalarExits(catalogue) {
  const states = catalogue.states, arcs = catalogue.transitions;
  if (states.length !== 640 || arcs.length !== 12160) throw Error("catalogue shape");
  const reverse = states.map(() => []);
  arcs.forEach((e, id) => reverse[e[1]].push([e[0], id]));
  const scalar = [8, 16, 14, 10, 2, 4];
  const carry = t => scalar[((t % 6) + 6) % 6] >= 10 ? 1 : 0;
  const digit = t => (scalar[((t % 6) + 6) % 6] + carry(t)) % 10;
  const result = {};
  for (const t of [4, 8, 12]) {
    const terminals = [];
    states.forEach((s, id) => {
      if (s[0] === carry(t-1) && s[1] === carry(t-1) &&
          s[2] === carry(t) && s[3] === carry(t) &&
          Math.floor((digit(t) + s[6] + s[4]) / 10) === carry(t+1) &&
          s[5] === Math.floor((digit(t) + s[6] + carry(t+1)) / 10)) terminals.push(id);
    });
    const distance = {}, nextArc = {}, queue = terminals.slice();
    terminals.forEach(id => distance[id] = 0);
    for (let head = 0; head < queue.length; head++) {
      const v = queue[head];
      for (const [u, edge] of reverse[v]) if (!(u in distance)) {
        distance[u] = distance[v] + 1; nextArc[u] = edge; queue.push(u);
      }
    }
    const bad = states.map((s,id) => ({id,state:s})).filter(x => !(x.id in distance));
    const histogram = {};
    Object.values(distance).forEach(d => histogram[d] = (histogram[d] || 0) + 1);
    result[t] = {phase_mod_12:t%12, terminal_ids:terminals, terminal_count:terminals.length,
      reachable_count:queue.length, bad_count:bad.length, bad_states:bad,
      distance_counts:histogram, distance, witness_next_arc:nextArc};
  }
  return {status:"COMPUTATIONAL_NEW_TERMINAL_CLASSIFICATION_ONLY",
    input_sha256:"c8bc4d1c1458accfaae28695d1c45b71f1e549b4165dcd248672d49d32644a0a",
    saved_states:640,saved_arcs:12160,arc_regenerations:0,old_classification_replays:0,
    scope:"New three-edge scalar terminal conditions only. Actual bridge remains uncompiled.",
    classifications:result};
}