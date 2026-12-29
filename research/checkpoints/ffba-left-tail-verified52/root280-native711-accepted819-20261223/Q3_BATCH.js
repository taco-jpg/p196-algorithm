async function q3Batch(limit,tools,store,load,H,J,U,put){
if(load("Root17:q3Pending"))return new Function("return ("+load("Root17:q3PersistSource")+")")()(tools,store,load,H,J,U,put);
const p=load("Root17:q3Plan"),qs=load("Root17:q3Queries"),cs=load("Root17:q3Chunks"),start=load("Root17:q3NextInput");
if(start!==qs.length||start>=p.inputs.length)throw Error("Q3 cursor");
const e=new Function("return ("+load("Root11:q13PackedEngineSource")+")")()(load("Root17:q3Nodes")),n0=e.nodes.length;
const rows=new Function("return ("+load("Root15:endpointTraversalSource")+")")(),check=new Function("return ("+load("Root15:exactCarryDiagnosticSource")+")")(),out=[],end=Math.min(start+limit,p.inputs.length);
for(let i=start;i<end;i++){const Q5=p.inputs[i],roots=e.inv(Q5,[],1,1,1),words=new Set(),keep=[],keptWords=new Map();let raw=0;
for(const r of roots)for(const row of rows(e.nodes,r)){raw++;const[Q3,sourcePort,imagePort]=row;if(Q3.length!==Q5.length||![0,1].includes(sourcePort)||![0,1].includes(imagePort))throw Error("Q3 annotated shape");words.add(Q3.join(","));if(check(Q3,4,sourcePort)){keep.push(row);keptWords.set(Q3.join(","),Q3);}}
if(raw!==roots.reduce((s,r)=>s+e.nodes[r][8],0))throw Error("Q3 row count");
out.push({index:i,epoch:load("Root17:q3Epoch"),Q5,roots,raw_count:raw,unique_count:words.size,kept_endpoints:keep,kept_words:[...keptWords.values()]});}
const key="Root17:q3Chunk"+(cs.length+1),packet={schema:"p196-q3-annotated-dag-chunk/v1",status:"COMPUTATIONAL_ONLY_FINITE_LEAN_COVERAGE_PENDING",epoch:load("Root17:q3Epoch"),dag_base:load("Root17:q3EpochBaseBlob")||null,plan:load("Root17:q3PlanBlob"),engine:load("Root11:q13PackedEngineSourceBlob"),query_start:start,query_end:end,node_start:n0,node_end:e.nodes.length,queries:out,nodes:e.nodes.slice(n0)};
notify({computed_chunk:H.id(JSON.stringify(packet)),key,query_start:start,query_end:end,scope:"Computed; durability pending exact create/readback"});
store("Root17:q3PendingNodes",e.nodes);store("Root17:q3Pending",{phase:"computed",key,packet});
return new Function("return ("+load("Root17:q3PersistSource")+")")()(tools,store,load,H,J,U,put);
}