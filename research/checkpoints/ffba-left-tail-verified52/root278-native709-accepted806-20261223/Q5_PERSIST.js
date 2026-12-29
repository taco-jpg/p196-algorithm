async function persist(tools,store,load,H,J,U,put){
const pending=load("Root16:q5Pending"),packet=pending.packet,cs=load("Root16:q5Chunks");
if(pending.phase==="computed"){
if(load("Root16:q5NextInput")!==packet.query_start)throw Error("Pending start");
const id=await put(pending.key,JSON.stringify(packet),true,tools,store,load,H,J,U);
cs.push({key:pending.key,...id,epoch:packet.epoch,query_start:packet.query_start,query_end:packet.query_end,node_start:packet.node_start,node_end:packet.node_end});
store("Root16:q5Nodes",load("Root16:q5PendingNodes"));store("Root16:q5Queries",[...load("Root16:q5Queries"),...packet.queries]);store("Root16:q5Chunks",cs);store("Root16:q5NextInput",packet.query_end);
pending.phase="chunk_saved";pending.id=id;store("Root16:q5Pending",pending);}
if(load("Root16:q5NextInput")!==packet.query_end)throw Error("Pending end");
await put("Root16:q5Current",{schema:"p196-q5-current/v2",status:"COMPUTATIONAL_ONLY_NATIVE_PENDING",epoch:load("Root16:q5Epoch"),dag_base:load("Root16:q5EpochBaseBlob")||null,epoch_bases:load("Root16:q5EpochBases")||[],plan:load("Root16:q5PlanBlob"),batch:load("Root16:q5BatchSourceBlob"),completed:packet.query_end,total:load("Root16:q5Plan").inputs.length,nodes:packet.node_end,chunks:cs},false,tools,store,load,H,J,U);
store("Root16:q5Pending",null);store("Root16:q5PendingNodes",null);
return{completed:packet.query_end,total:load("Root16:q5Plan").inputs.length,nodes:packet.node_end,surviving_queries:packet.queries.filter(q=>q.kept_words.length).length,Q5_rows:packet.queries.reduce((a,q)=>a+q.kept_words.length,0),chunk:pending.id,current:load("Root16:q5CurrentBlob")};}