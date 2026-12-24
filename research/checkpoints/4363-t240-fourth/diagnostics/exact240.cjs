'use strict';
// Read-only exact240 support diagnostic. No SAT search or live query mutation.
const fs=require('fs'),path=require('path'),crypto=require('crypto');
const bytes=fs.readFileSync(process.argv[2]||path.join(__dirname,'fourth-graph.json'));
const blob=crypto.createHash('sha1').update(Buffer.from('blob '+bytes.length+'\0')).update(bytes).digest('hex');
if(blob!=='25755077203c8f43e40788f411b347045a3c580e')throw Error('Wrong graph input');
const g=JSON.parse(bytes.toString('utf8'));
function analyzeFourth(g) {
  const phases=g.stages[8], nodes=[], index=new Map();
  for(let p=0;p<12;p++)for(const code of phases[p]){index.set(p+":"+code,nodes.length);nodes.push({p,code});}
  const adj=nodes.map(()=>[]), phaseNodes=phases.map((xs,p)=>new Set(xs.map(c=>index.get(p+":"+c))));
  for(let p=0;p<12;p++)for(const [a,b]of g.finalEdges[p]){const i=index.get(p+":"+a),j=index.get(((p+1)%12)+":"+b);if(i===undefined||j===undefined)throw Error("edge endpoint absent");adj[i].push(j);}
  const allowed=Array.from({length:240},(_,t)=>phaseNodes[t%12]), supported=Array.from({length:240},()=>new Set()), supportedEdges=Array.from({length:240},()=>new Set());
  let viableRoots=0;
  for(const root of allowed[0]){
    const fw=[new Set([root])];
    for(let t=0;t<240;t++){const next=new Set();for(const i of fw[t])for(const j of adj[i])if(allowed[(t+1)%240].has(j))next.add(j);fw.push(next);}
    if(!fw[240].has(root))continue;viableRoots++;let back=new Set([root]);
    for(let t=239;t>=0;t--){const cur=new Set();for(const i of fw[t])for(const j of adj[i])if(back.has(j)){cur.add(i);supportedEdges[t].add(i+":"+j);}for(const i of cur)supported[t].add(i);back=cur;}
  }
  let initialEdges=0;for(let t=0;t<240;t++)for(const i of allowed[t])initialEdges+=adj[i].length;
  const unsupportedNodes=[],unsupportedEdges=[];
  for(let t=0;t<240;t++)for(const i of allowed[t]){
    if(!supported[t].has(i))unsupportedNodes.push({t,code:nodes[i].code});
    for(const j of adj[i])if(!supportedEdges[t].has(i+":"+j))unsupportedEdges.push({t,from:nodes[i].code,to:nodes[j].code});
  }
  return {status:"COMPUTED_ONLY_NO_NEW_CUT",graph_source_commit:"1d2bf2fd46cd09f75a4718e5b6e54a3f876d46e3",stage:8,phase_count:12,actual_time_length:240,phase_graph_nodes:nodes.length,phase_graph_edges:adj.reduce((n,a)=>n+a.length,0),viableRoots,initialRoots:allowed[0].size,initialNodeTimePairs:allowed.reduce((n,a)=>n+a.size,0),supportedNodeTimePairs:supported.reduce((n,a)=>n+a.size,0),initialEdgeTimePairs:initialEdges,supportedEdgeTimePairs:supportedEdges.reduce((n,a)=>n+a.size,0),unsupportedNodes,unsupportedEdges,method:"Exact forward/backward support over240 layers for each independent phase0 root; no12-apart row equality. Reuses the earlier paired-graph dynamic-programming core."};
}
process.stdout.write(JSON.stringify(analyzeFourth(g),null,2)+'\n');
