async function persist(tools,store,load,H,J,U,put){
const pending=load("Root17:q3Pending"),packet=pending.packet,cs=load("Root17:q3Chunks");
if(pending.phase==="computed"){
if(load("Root17:q3NextInput")!==packet.query_start)throw Error("Pending start");
const id=await put(pending.key,JSON.stringify(packet),true,tools,store,load,H,J,U);
cs.push({key:pending.key,...id,epoch:packet.epoch,query_start:packet.query_start,query_end:packet.query_end,node_start:packet.node_start,node_end:packet.node_end});
store("Root17:q3Nodes",load("Root17:q3PendingNodes"));store("Root17:q3Queries",[...load("Root17:q3Queries"),...packet.queries]);store("Root17:q3Chunks",cs);store("Root17:q3NextInput",packet.query_end);
pending.phase="chunk_saved";pending.id=id;store("Root17:q3Pending",pending);}
if(load("Root17:q3NextInput")!==packet.query_end)throw Error("Pending end");
await put("Root17:q3Current",{schema:"p196-q3-current/v2",status:"COMPUTATIONAL_ONLY_NATIVE_PENDING",epoch:load("Root17:q3Epoch"),dag_base:load("Root17:q3EpochBaseBlob")||null,epoch_bases:load("Root17:q3EpochBases")||[],plan:load("Root17:q3PlanBlob"),batch:load("Root17:q3BatchSourceBlob"),completed:packet.query_end,total:load("Root17:q3Plan").inputs.length,nodes:packet.node_end,chunks:cs},false,tools,store,load,H,J,U);
store("Root17:q3Pending",null);store("Root17:q3PendingNodes",null);
return{completed:packet.query_end,total:load("Root17:q3Plan").inputs.length,nodes:packet.node_end,surviving_queries:packet.queries.filter(q=>q.kept_words.length).length,Q3_rows:packet.queries.reduce((a,q)=>a+q.kept_words.length,0),chunk:pending.id,current:load("Root17:q3CurrentBlob")};}