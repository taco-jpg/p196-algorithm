async function q5Batch(limit,tools,store,load,H,J,U,put){
if(load("Root16:q5Pending"))return new Function("return ("+load("Root16:q5PersistSource")+")")()(tools,store,load,H,J,U,put);
const p=load("Root16:q5Plan"),qs=load("Root16:q5Queries"),cs=load("Root16:q5Chunks"),start=load("Root16:q5NextInput");
if(start!==qs.length||start>=p.inputs.length)throw Error("Q5 cursor");
const e=new Function("return ("+load("Root11:q13PackedEngineSource")+")")()(load("Root16:q5Nodes")),n0=e.nodes.length;
const rows=new Function("return ("+load("Root15:endpointTraversalSource")+")")(),check=new Function("return ("+load("Root15:exactCarryDiagnosticSource")+")")(),out=[],end=Math.min(start+limit,p.inputs.length);
for(let i=start;i<end;i++){const Q7=p.inputs[i],roots=e.inv(Q7,[],1,0,1),words=new Set(),keep=[],keptWords=new Map();let raw=0;
for(const r of roots)for(const row of rows(e.nodes,r)){raw++;const[Q5,sourcePort,imagePort]=row;if(Q5.length!==Q7.length||![0,1].includes(sourcePort)||![0,1].includes(imagePort))throw Error("Q5 annotated shape");words.add(Q5.join(","));if(check(Q5,1,sourcePort)){keep.push(row);keptWords.set(Q5.join(","),Q5);}}
if(raw!==roots.reduce((s,r)=>s+e.nodes[r][8],0))throw Error("Q5 row count");
out.push({index:i,epoch:load("Root16:q5Epoch"),Q7,roots,raw_count:raw,unique_count:words.size,kept_endpoints:keep,kept_words:[...keptWords.values()]});}
const key="Root16:q5Chunk"+(cs.length+1),packet={schema:"p196-q5-annotated-dag-chunk/v1",status:"COMPUTATIONAL_ONLY_FINITE_LEAN_COVERAGE_PENDING",epoch:load("Root16:q5Epoch"),dag_base:load("Root16:q5EpochBaseBlob")||null,plan:load("Root16:q5PlanBlob"),engine:load("Root11:q13PackedEngineSourceBlob"),query_start:start,query_end:end,node_start:n0,node_end:e.nodes.length,queries:out,nodes:e.nodes.slice(n0)};
store("Root16:q5PendingNodes",e.nodes);store("Root16:q5Pending",{phase:"computed",key,packet});
return new Function("return ("+load("Root16:q5PersistSource")+")")()(tools,store,load,H,J,U,put);
}