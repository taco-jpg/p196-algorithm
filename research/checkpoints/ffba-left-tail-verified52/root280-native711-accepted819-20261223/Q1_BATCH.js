async function q1Batch(limit,tools,store,load,H,J,U,put){
if(load("Root18:q1Pending"))return new Function("return ("+load("Root18:q1PersistSource")+")")()(tools,store,load,H,J,U,put);
const p=load("Root18:q1Plan"),qs=load("Root18:q1Queries"),cs=load("Root18:q1Chunks"),start=load("Root18:q1NextInput");
if(start!==qs.length||start>=p.inputs.length)throw Error("Q1 cursor");
const e=new Function("return ("+load("Root11:q13PackedEngineSource")+")")()(load("Root18:q1Nodes")),n0=e.nodes.length;
const rows=new Function("return ("+load("Root15:endpointTraversalSource")+")")(),check=new Function("return ("+load("Root15:exactCarryDiagnosticSource")+")")(),out=[],end=Math.min(start+limit,p.inputs.length);
for(let i=start;i<end;i++){const Q3=p.inputs[i],roots=[e.pp(Q3,[],1,0,1,0,4)],words=new Set(),keep=[],keptWords=new Map();let raw=0;
for(const r of roots)for(const row of rows(e.nodes,r)){raw++;const[Q1,sourcePort,imagePort]=row;if(Q1.length!==Q3.length||![0,1].includes(sourcePort)||![0,1].includes(imagePort))throw Error("Q1 annotated shape");words.add(Q1.join(","));if(check(Q1,4,sourcePort)){keep.push(row);keptWords.set(Q1.join(","),Q1);}}
if(raw!==roots.reduce((s,r)=>s+e.nodes[r][8],0))throw Error("Q1 row count");
out.push({index:i,epoch:load("Root18:q1Epoch"),Q3,roots,raw_count:raw,unique_count:words.size,kept_endpoints:keep,kept_words:[...keptWords.values()]});}
const key="Root18:q1Chunk"+(cs.length+1),packet={schema:"p196-q1-annotated-dag-chunk/v1",status:"COMPUTATIONAL_ONLY_FINITE_LEAN_COVERAGE_PENDING",epoch:load("Root18:q1Epoch"),dag_base:load("Root18:q1EpochBaseBlob")||null,plan:load("Root18:q1PlanBlob"),engine:load("Root11:q13PackedEngineSourceBlob"),query_start:start,query_end:end,node_start:n0,node_end:e.nodes.length,queries:out,nodes:e.nodes.slice(n0)};
notify({computed_chunk:H.id(JSON.stringify(packet)),key,query_start:start,query_end:end,scope:"Computed; durability pending exact create/readback"});
store("Root18:q1PendingNodes",e.nodes);store("Root18:q1Pending",{phase:"computed",key,packet});
return new Function("return ("+load("Root18:q1PersistSource")+")")()(tools,store,load,H,J,U,put);
}