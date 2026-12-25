import fs from 'node:fs';
import { applySixDelta } from './decode_delta.mjs';
// Only saved-record decoding and lookup; no inverse generator.
const [basePath,deltaPath] = process.argv.slice(2);
const graph = applySixDelta(JSON.parse(fs.readFileSync(basePath,'utf8')),JSON.parse(fs.readFileSync(deltaPath,'utf8'))).graph;
const starts = [4,13,5,14,6,15].map(v => [18,16,13,5,15,v]);
const chainCases = starts.map(start => {
  const words=[start];
  for(let i=0;i<4;i++){
    const node=graph[words.at(-1).join(',')];
    if(!node || node.sources.length!==1)throw new Error('Missing or nonunique saved chain row');
    words.push(node.sources[0].split(',').map(Number));
  }
  return words;
});
const forkKeys=[...new Set(chainCases.flatMap(words=>graph[words.at(-1).join(',')].sources))];
const memo=new Map(),active=new Set();
function rank(k){
  if(memo.has(k))return memo.get(k);
  const row=graph[k];if(!row || active.has(k))return null;
  active.add(k);let r=0;
  for(const child of row.sources){const c=rank(child);if(c===null){r=null;break;}r=Math.max(r,c+1);}
  active.delete(k);memo.set(k,r);return r;
}
const closed=forkKeys.filter(k=>rank(k)!==null),open=forkKeys.filter(k=>rank(k)===null),nodes={};
function collect(k){if(nodes[k])return;nodes[k]=graph[k];for(const c of graph[k].sources)collect(c);}
closed.forEach(collect);
const data={chain_cases:chainCases,closed_roots:closed.map(k=>({word:k.split(',').map(Number),rank:rank(k)})),remaining_lifted_sources:open.map(k=>k.split(',').map(Number)),closed_nodes:nodes};
process.stdout.write(JSON.stringify(data,null,2)+'\n');
