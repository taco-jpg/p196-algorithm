async function q11Batch(limit,tools,store,load,H,J,U,put){
if(load("Root12:q11Pending"))return new Function("return ("+load("Root12:q11PersistSource")+")")()(tools,store,load,H,J,U,put);
const p=load("Root12:q11Plan"),qs=load("Root12:q11Queries"),cs=load("Root12:q11Chunks"),start=load("Root12:q11NextInput");
if(start!==qs.length||start>=p.inputs.length)throw Error("Q11 cursor");
const e=new Function("return ("+load("Root11:q13PackedEngineSource")+")")()(load("Root12:q11Nodes")),n0=e.nodes.length;
const kr=new Function("return ("+load("Root9:knownReverseDiagnosticSource")+")")(),old=new Function("knownReverse","return ("+load("Root9:terminalPrefixStrongDiagnosticSource")+")")(kr),f=new Function("knownReverse","return ("+load("Root11:zeroCandidateChecker")+")")(kr);
const out=[],end=Math.min(start+limit,p.inputs.length);
for(let i=start;i<end;i++){const C=p.inputs[i],roots=e.inv(C,[],1,1,2),seen=new Set(),keep=[];let raw=0,oldCount=0;
for(const r of roots)for(const D of e.rows(r)){raw++;const key=D.join(",");if(seen.has(key))continue;seen.add(key);if(old(D,6).possible)oldCount++;if(f(D,6).possible)keep.push(D);}
if(raw!==roots.reduce((s,r)=>s+e.nodes[r][8],0))throw Error("Q11 row count");
out.push({index:i,epoch:load("Root12:q11Epoch"),C,roots,raw_count:raw,unique_count:seen.size,old_terminal_compatible_count:oldCount,terminal_compatible:keep});}
const key="Root12:q11Chunk"+(cs.length+1),packet={schema:"p196-q11-dag-chunk/v2",status:"COMPUTATIONAL_ONLY_NATIVE_PENDING",epoch:load("Root12:q11Epoch"),dag_base:load("Root12:q11EpochBaseBlob")||null,engine:load("Root11:q13PackedEngineSourceBlob"),query_start:start,query_end:end,node_start:n0,node_end:e.nodes.length,queries:out,nodes:e.nodes.slice(n0)};
store("Root12:q11PendingNodes",e.nodes);store("Root12:q11Pending",{phase:"computed",key,packet});
return new Function("return ("+load("Root12:q11PersistSource")+")")()(tools,store,load,H,J,U,put);
}