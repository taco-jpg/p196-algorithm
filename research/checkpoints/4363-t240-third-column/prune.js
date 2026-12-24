const { buildT240ThirdProjection } = require('./graph.js');
const p = buildT240ThirdProjection();
let live = new Set(p.nodes.map((_,i)=>i));
const stages = [[...live]], counts=[live.size];
for (let k=0;k<100;k++) {
  const incoming = new Set();
  for (const i of live) for (const j of p.edges[i])
    if (live.has(j)) incoming.add(j);
  const next = new Set([...live].filter(i =>
    incoming.has(i) && p.edges[i].some(j=>live.has(j))));
  if (next.size===live.size) break;
  live=next; stages.push([...live]); counts.push(live.size);
}
const tables=stages.map(ids=>Array.from({length:12},(_,phase)=>
  ids.filter(i=>p.nodes[i].p===phase).map(i=>19*p.nodes[i].x+p.nodes[i].z)));
console.log(JSON.stringify({classification:"COMPUTED generator; the Lean kernel certificate supplies correctness",counts,tables},null,2));
