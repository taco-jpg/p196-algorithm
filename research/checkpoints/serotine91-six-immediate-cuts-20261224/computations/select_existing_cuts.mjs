// Read-only extraction from two frozen graph files; no inverse calls or graph expansion.
import fs from "node:fs";
import { applySixDelta } from "./decode_delta.mjs";

const [basePath, deltaPath, oldRankSourcePath, outputPath] = process.argv.slice(2);
if (![basePath, deltaPath, oldRankSourcePath, outputPath].every(Boolean))
  throw new Error("usage: node select_existing_cuts.mjs base.json delta.json oldRank.lean result.json");
const base = JSON.parse(fs.readFileSync(basePath, "utf8"));
const delta = JSON.parse(fs.readFileSync(deltaPath, "utf8"));
const graph = applySixDelta(base, delta).graph;
const oldSource = fs.readFileSync(oldRankSourcePath, "utf8");
const oldNodes = [...oldSource.matchAll(/RankTree\.node\s+(\d+)\s+\[([\d,\s]+)\]\s+(\d+)/g)].map(m => ({
  code: Number(m[1]), word: m[2].split(",").map(Number), rank: Number(m[3])
}));
if (oldNodes.length !== 194 || oldNodes.some(x => x.word.reduce((a,d) => 19*a+d,1) !== x.code))
  throw new Error("Original accepted 194-word domain differs");
const oldSet = new Set(oldNodes.map(x => x.word.join(",")));

// Reverse Kahn pass. Unknown boundary sources remain unresolved; they are never treated as leaves.
const remaining = new Map(), parents = new Map(), maxChild = new Map(), rank = new Map(), queue = [];
for (const [key, node] of Object.entries(graph)) {
  const sources = [...new Set(node.sources)];
  remaining.set(key, sources.length);
  maxChild.set(key, -1);
  if (sources.length === 0) { rank.set(key,0); queue.push(key); }
  for (const source of sources) {
    if (!parents.has(source)) parents.set(source,[]);
    parents.get(source).push(key);
  }
}
for (let i=0; i<queue.length; i++) {
  const key=queue[i];
  for (const parent of parents.get(key) ?? []) {
    remaining.set(parent,remaining.get(parent)-1);
    maxChild.set(parent,Math.max(maxChild.get(parent),rank.get(key)));
    if (remaining.get(parent)===0) {
      rank.set(parent,maxChild.get(parent)+1);
      queue.push(parent);
    }
  }
}
const choices = [
  {current:[1,7,15,10,9,8],removed:[10,6,9,1,17,0]},
  {current:[1,7,15,11,4,6],removed:[10,6,9,2,2,13]},
  {current:[1,7,15,11,4,7],removed:[10,6,9,2,2,14]}
];
const seen=new Set();
function visit(key) {
  if (seen.has(key)) return;
  if (!rank.has(key)) throw new Error("Selected closure is unresolved");
  seen.add(key);
  const node=graph[key];
  if (oldSet.has(node.target.slice(0,5).join(","))) throw new Error("Selected closure duplicates old five-domain");
  if (node.target.slice(0,3).join(",")==="10,15,18") throw new Error("Existing Remaining13 exclusion must be reused");
  for (const source of node.sources) visit(source);
}
for (const choice of choices) visit(choice.removed.join(","));
if (seen.size!==5) throw new Error("Expected exactly five new nodes");
const nodes=[...seen].map(key=>({key,rank:rank.get(key),...graph[key],
  projection_in_accepted_domain:oldSet.has(graph[key].target.slice(0,5).join(","))}));
const cuts=choices.map(x=>{
  const node=graph[x.current.join(",")];
  const rows=node.rows.filter(r=>r.source.join(",")===x.removed.join(","));
  if (!rows.length) throw new Error("Not an immediate alternative in the saved graph");
  return {...x, matching_saved_ports:rows, original_distinct_predecessors:node.sources.length,
    distinct_predecessors_after_this_cut:node.sources.length-1};
});
fs.writeFileSync(outputPath,JSON.stringify({status:"COMPUTATIONAL_EXTRACTION_ONLY",
  inverse_calls:0, graph_expansion:0,graph_nodes:Object.keys(graph).length,
  closed_acyclic_nodes:rank.size,old_five_domain:oldNodes.length,nodes,cuts},null,2)+"\n");
