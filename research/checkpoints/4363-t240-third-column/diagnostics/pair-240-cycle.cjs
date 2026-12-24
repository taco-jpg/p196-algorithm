'use strict';
// Read-only diagnostic; supply joined-frontier.json from126d1af27b0a0df49976840e290d69d65f539442.
const fs=require('fs'),path=require('path');
if(!process.argv[2])throw Error('Supply pinned joined-frontier.json');
const cp=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
const g=JSON.parse(fs.readFileSync(path.join(__dirname,'pair-graph.json'),'utf8'));
if(cp.nodes!==52425||cp.failures!==47464||cp.frames.length!==20)throw Error('Wrong cursor');
const active=cp.rootDomains.slice();
for(const f of cp.frames)for(const [v,m] of f.delta){if(!m||(m&active[v])!==m)throw Error('Non-monotone delta');active[v]=m;}
function analyze(d,nodes,edges,cyclic){
 const allowed=Array.from({length:240},(_,t)=>new Set(nodes.map((n,i)=>n.p===t%12&&cyclic.has(i)&&(d[23*t+20]&(1<<n.z))&&(d[23*t+21]&(1<<n.x))?i:-1).filter(i=>i>=0)));
 const supported=Array.from({length:240},()=>new Set());let viableRoots=0;
 for(const root of allowed[0]){
 const fw=[new Set([root])];
 for(let t=0;t<240;t++){const next=new Set();for(const i of fw[t])for(const j of edges[i])if(allowed[(t+1)%240].has(j))next.add(j);fw.push(next);}
 if(!fw[240].has(root))continue;viableRoots++;let back=new Set([root]);
 for(let t=239;t>=0;t--){const cur=new Set();for(const i of fw[t])if(edges[i].some(j=>back.has(j)))cur.add(i);for(const i of cur)supported[t].add(i);back=cur;}
 }
 function bc(x){let c=0;for(;x;x&=x-1)c++;return c;}
 let pairRemoved=0,valueRemoved=0,changedRows=0;const detail=[];
 for(let t=0;t<240;t++){pairRemoved+=allowed[t].size-supported[t].size;
 let z0=0,x0=0,z1=0,x1=0;
 for(const i of allowed[t]){z0|=1<<nodes[i].z;x0|=1<<nodes[i].x;}
 for(const i of supported[t]){z1|=1<<nodes[i].z;x1|=1<<nodes[i].x;}
 const rm=bc(z0)-bc(z1)+bc(x0)-bc(x1);valueRemoved+=rm;
 if(allowed[t].size!==supported[t].size){changedRows++;detail.push({t,pairs_before:allowed[t].size,pairs_after:supported[t].size,values_removed:rm});}
 }
 return{viableRoots,initialRoots:allowed[0].size,initialPairs:allowed.reduce((a,s)=>a+s.size,0),supportedPairs:supported.reduce((a,s)=>a+s.size,0),pairRemoved,valueRemoved,changedRows,detail};
}
const result={status:'COMPUTATIONAL_DIAGNOSTIC_ONLY',cursor:'126d1af27b0a0df49976840e290d69d65f539442',decisions:cp.nodes,failures:cp.failures,original_frames:cp.frames.length,method:'Exact240-layer closed walks through the already necessary paired graph; no equality of12-apart rows',root:analyze(cp.rootDomains,g.nodes,g.edges,new Set(g.retained_node_ids)),savedParent:analyze(active,g.nodes,g.edges,new Set(g.retained_node_ids))};
process.stdout.write(JSON.stringify(result,null,2)+'\n');
