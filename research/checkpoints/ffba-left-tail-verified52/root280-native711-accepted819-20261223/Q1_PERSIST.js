async function persist(tools,store,load,H,J,U,put){
const pending=load("Root18:q1Pending"),packet=pending.packet,cs=load("Root18:q1Chunks");
if(pending.phase==="computed"){
if(load("Root18:q1NextInput")!==packet.query_start)throw Error("Pending start");
const id=await put(pending.key,JSON.stringify(packet),true,tools,store,load,H,J,U);
cs.push({key:pending.key,...id,epoch:packet.epoch,query_start:packet.query_start,query_end:packet.query_end,node_start:packet.node_start,node_end:packet.node_end});
store("Root18:q1Nodes",load("Root18:q1PendingNodes"));store("Root18:q1Queries",[...load("Root18:q1Queries"),...packet.queries]);store("Root18:q1Chunks",cs);store("Root18:q1NextInput",packet.query_end);
pending.phase="chunk_saved";pending.id=id;store("Root18:q1Pending",pending);}
if(load("Root18:q1NextInput")!==packet.query_end)throw Error("Pending end");
await put("Root18:q1Current",{schema:"p196-q1-current/v2",status:"COMPUTATIONAL_ONLY_NATIVE_PENDING",epoch:load("Root18:q1Epoch"),dag_base:load("Root18:q1EpochBaseBlob")||null,epoch_bases:load("Root18:q1EpochBases")||[],plan:load("Root18:q1PlanBlob"),batch:load("Root18:q1BatchSourceBlob"),completed:packet.query_end,total:load("Root18:q1Plan").inputs.length,nodes:packet.node_end,chunks:cs},false,tools,store,load,H,J,U);
store("Root18:q1Pending",null);store("Root18:q1PendingNodes",null);
return{completed:packet.query_end,total:load("Root18:q1Plan").inputs.length,nodes:packet.node_end,surviving_queries:packet.queries.filter(q=>q.kept_words.length).length,Q1_rows:packet.queries.reduce((a,q)=>a+q.kept_words.length,0),chunk:pending.id,current:load("Root18:q1CurrentBlob")};}