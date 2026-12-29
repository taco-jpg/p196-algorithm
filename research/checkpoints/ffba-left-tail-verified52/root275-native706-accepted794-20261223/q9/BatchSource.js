async function q9Batch(limit,tools,store,load,H,J,U,put){
if(load("Root13:q9Pending"))return new Function("return ("+load("Root13:q9PersistSource")+")")()(tools,store,load,H,J,U,put);
const p=load("Root13:q9Plan"),qs=load("Root13:q9Queries"),cs=load("Root13:q9Chunks"),start=load("Root13:q9NextInput");
if(start!==qs.length||start>=p.inputs.length)throw Error("Q9 cursor");
const e=new Function("return ("+load("Root11:q13PackedEngineSource")+")")()(load("Root13:q9Nodes")),n0=e.nodes.length;
const kr=new Function("return ("+load("Root9:knownReverseDiagnosticSource")+")")(),old=new Function("knownReverse","return ("+load("Root9:terminalPrefixStrongDiagnosticSource")+")")(kr),f=new Function("knownReverse","return ("+load("Root11:zeroCandidateChecker")+")")(kr);
const out=[],end=Math.min(start+limit,p.inputs.length);
for(let i=start;i<end;i++){const D=p.inputs[i],roots=e.inv(D,[],1,1,6),seen=new Set(),keep=[];let raw=0,oldCount=0;
for(const r of roots)for(const Z of e.rows(r)){raw++;const key=Z.join(",");if(seen.has(key))continue;seen.add(key);if(old(Z,8).possible)oldCount++;if(f(Z,8).possible)keep.push(Z);}
if(raw!==roots.reduce((s,r)=>s+e.nodes[r][8],0))throw Error("Q9 row count");
out.push({index:i,epoch:load("Root13:q9Epoch"),D,roots,raw_count:raw,unique_count:seen.size,old_terminal_compatible_count:oldCount,terminal_compatible:keep});}
const key="Root13:q9Chunk"+(cs.length+1),packet={schema:"p196-q9-dag-chunk/v2",status:"COMPUTATIONAL_ONLY_NATIVE_PENDING",epoch:load("Root13:q9Epoch"),dag_base:load("Root13:q9EpochBaseBlob")||null,engine:load("Root11:q13PackedEngineSourceBlob"),query_start:start,query_end:end,node_start:n0,node_end:e.nodes.length,queries:out,nodes:e.nodes.slice(n0)};
store("Root13:q9PendingNodes",e.nodes);store("Root13:q9Pending",{phase:"computed",key,packet});
return new Function("return ("+load("Root13:q9PersistSource")+")")()(tools,store,load,H,J,U,put);
}