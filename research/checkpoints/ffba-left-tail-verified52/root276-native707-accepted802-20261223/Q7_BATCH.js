async function q7Batch(limit,tools,store,load,H,J,U,put){
if(load("Root14:q7Pending"))return new Function("return ("+load("Root14:q7PersistSource")+")")()(tools,store,load,H,J,U,put);
const p=load("Root14:q7Plan"),qs=load("Root14:q7Queries"),cs=load("Root14:q7Chunks"),start=load("Root14:q7NextInput");
if(start!==qs.length||start>=p.inputs.length)throw Error("Q7 cursor");
const e=new Function("return ("+load("Root11:q13PackedEngineSource")+")")()(load("Root14:q7Nodes")),n0=e.nodes.length;
const kr=new Function("return ("+load("Root9:knownReverseDiagnosticSource")+")")(),old=new Function("knownReverse","return ("+load("Root9:terminalPrefixStrongDiagnosticSource")+")")(kr),f=new Function("knownReverse","return ("+load("Root11:zeroCandidateChecker")+")")(kr);
const out=[],end=Math.min(start+limit,p.inputs.length);
for(let i=start;i<end;i++){const Z=p.inputs[i],roots=[e.pp(Z,[],0,1,1,0,7),e.pp(Z,[],0,1,1,1,8)],seen=new Set(),keep=[];let raw=0,oldCount=0;
for(const r of roots)for(const V of e.rows(r)){raw++;const key=V.join(",");if(seen.has(key))continue;seen.add(key);if(old(V,7).possible)oldCount++;if(f(V,7).possible)keep.push(V);}
if(raw!==roots.reduce((s,r)=>s+e.nodes[r][8],0))throw Error("Q7 row count");
out.push({index:i,epoch:load("Root14:q7Epoch"),Z,roots,raw_count:raw,unique_count:seen.size,old_terminal_compatible_count:oldCount,terminal_compatible:keep});}
const key="Root14:q7Chunk"+(cs.length+1),packet={schema:"p196-q7-dag-chunk/v2",status:"COMPUTATIONAL_ONLY_NATIVE_PENDING",epoch:load("Root14:q7Epoch"),dag_base:load("Root14:q7EpochBaseBlob")||null,engine:load("Root11:q13PackedEngineSourceBlob"),query_start:start,query_end:end,node_start:n0,node_end:e.nodes.length,queries:out,nodes:e.nodes.slice(n0)};
store("Root14:q7PendingNodes",e.nodes);store("Root14:q7Pending",{phase:"computed",key,packet});
return new Function("return ("+load("Root14:q7PersistSource")+")")()(tools,store,load,H,J,U,put);
}