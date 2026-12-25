import fs from "node:fs";

function recoverRestricted(base,delta,earlierSource,savedTargets){
 const graph=JSON.parse(JSON.stringify(base.graph));
 const word=id=>{const w=[];for(let i=0;i<6;i++){w.unshift(id%19);id=Math.floor(id/19);}return w;};
 const bits=n=>Array.from({length:7},(_,i)=>(n>>i)&1);
 for(const[id,depth,width,raw]of delta.new_graph){const target=word(id),rows=raw.map(([s,carry,l,b])=>({source:word(s),carry,low:bits(l),back:bits(b)}));graph[target.join(",")]={target,depth,minimum_admissible_width:width,rows,sources:[...new Set(rows.map(r=>r.source.join(",")))]};}
 const rank5=new Map([...earlierSource.matchAll(/\(RankTree\.node\s+\d+\s+(\[[\d,\s]+\])\s+(\d+)/g)].map(m=>[JSON.parse(m[1]).join(","),+m[2]]));
 const cases5=JSON.parse(earlierSource.match(/def remainingCases : List \(Word × List Word\) := ([^\n]+)/)[1].replace(/\(/g,"[").replace(/\)/g,"]"));
 const allowed5=new Map(cases5.map(([p,opts])=>[p.join(","),new Set(opts.map(w=>w.join(",")))]));
 const roots=new Map(),cases=[],currentRows=[];
 for(const item of savedTargets){
  const key=item.word.join(","),row=graph[key];if(!row)throw new Error("Missing saved target");
  const altMap=new Map(item.alternatives.map(x=>[x.word.join(","),x]));
  if(JSON.stringify([...altMap.keys()].sort())!==JSON.stringify([...row.sources].sort()))throw new Error("Saved target discrepancy");
  const allowed=allowed5.get(item.word.slice(0,5).join(","));
  const eligible=row.sources.map(k=>altMap.get(k)).filter(a=>allowed.has(a.word.slice(0,5).join(",")));
  for(const a of eligible)if(a.rank!==null)roots.set(a.word.join(","),{word:a.word,saved_rank:a.rank});
  cases.push({target:item.word,shallow_age:6,shallow_options:eligible.filter(a=>a.rank===null||a.rank>4).map(a=>a.word),deep_age:10,deep_options:eligible.filter(a=>a.rank===null).map(a=>a.word)});
  currentRows.push(row);
 }
 const memo=new Map(),active=new Set();
 function close(key){
  if(memo.has(key))return memo.get(key);
  const p5=key.split(",").slice(0,5).join(",");
  if(rank5.has(p5)){const node={word:key.split(",").map(Number),rank:rank5.get(p5),reuse:{kind:"EarlierFiveAncestryCuts",prefix:p5.split(",").map(Number),rank:rank5.get(p5)}};memo.set(key,node);return node;}
  if(active.has(key))throw new Error("Cycle in restricted closed subset");
  const row=graph[key];if(!row)throw new Error("Missing closed row "+key);
  active.add(key);const children=row.sources.map(close);active.delete(key);
  const rank=children.length?1+Math.max(...children.map(n=>n.rank)):0,node={word:row.target,rank,reuse:null,rows:row.rows,sources:row.sources};
  memo.set(key,node);return node;
 }
 for(const [key,root]of roots){const n=close(key);if(n.rank!==root.saved_rank)throw new Error("Rank changed during recovery");}
 const nodes=[...memo.values()].sort((a,b)=>a.word.join(",").localeCompare(b.word.join(",")));
 const newNodes=nodes.filter(n=>!n.reuse),reused=nodes.filter(n=>n.reuse);
 if(newNodes.length!==91||reused.length!==2||roots.size!==22)throw new Error("Restricted recovery counts differ");
 if(newNodes.some(n=>n.word.every((x,i)=>x===n.word[5-i])))throw new Error("Unexpected full palindrome");
 return{closure:{schema:"p196-earlier-six-restricted-closure-v1",status:"SAVED_DATA_RECOVERY_ONLY_UNCOMPILED",roots:[...roots.values()],nodes,new_rows:91,reused_rows:2,max_rank:8,new_inverse_queries:0,new_orbit_steps:0},cases,current_rows:currentRows,recovery:{status:"EXACT_RESTRICTED_RECOVERY_AFTER_EXEC_STORE_RESET",base_nodes:Object.keys(base.graph).length,decoded_nodes:Object.keys(graph).length,new_research_credit:0,new_inverse_queries:0}};
}

const [basePath, deltaPath, earlierSourcePath, savedTargetsPath, outputPath] = process.argv.slice(2);
if (!outputPath) throw new Error("Usage: node recover_subset.mjs BASE DELTA EARLIER_LEAN SAVED_TARGETS OUTPUT");
const value = recoverRestricted(JSON.parse(fs.readFileSync(basePath,"utf8")), JSON.parse(fs.readFileSync(deltaPath,"utf8")), fs.readFileSync(earlierSourcePath,"utf8"), JSON.parse(fs.readFileSync(savedTargetsPath,"utf8")));
fs.writeFileSync(outputPath, JSON.stringify(value,null,2)+"\n");
