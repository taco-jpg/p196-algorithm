async function persist(tools,store,load,H,J,U,put){
const pending=load("Root13:q9Pending"),packet=pending.packet,cs=load("Root13:q9Chunks");
if(pending.phase==="computed"){
if(load("Root13:q9NextInput")!==packet.query_start)throw Error("Pending start");
const id=await put(pending.key,JSON.stringify(packet),true,tools,store,load,H,J,U);
cs.push({key:pending.key,...id,epoch:packet.epoch,query_start:packet.query_start,query_end:packet.query_end,node_start:packet.node_start,node_end:packet.node_end});
store("Root13:q9Nodes",load("Root13:q9PendingNodes"));store("Root13:q9Queries",[...load("Root13:q9Queries"),...packet.queries]);store("Root13:q9Chunks",cs);store("Root13:q9NextInput",packet.query_end);
pending.phase="chunk_saved";pending.id=id;store("Root13:q9Pending",pending);}
if(load("Root13:q9NextInput")!==packet.query_end)throw Error("Pending end");
await put("Root13:q9Current",{schema:"p196-q9-current/v2",status:"COMPUTATIONAL_ONLY_NATIVE_PENDING",epoch:load("Root13:q9Epoch"),dag_base:load("Root13:q9EpochBaseBlob")||null,epoch_bases:load("Root13:q9EpochBases")||[],plan:load("Root13:q9PlanBlob"),batch:load("Root13:q9BatchSourceBlob"),completed:packet.query_end,total:load("Root13:q9Plan").inputs.length,nodes:packet.node_end,chunks:cs},false,tools,store,load,H,J,U);
store("Root13:q9Pending",null);store("Root13:q9PendingNodes",null);
return{completed:packet.query_end,total:load("Root13:q9Plan").inputs.length,nodes:packet.node_end,surviving_queries:packet.queries.filter(q=>q.terminal_compatible.length).length,Z_rows:packet.queries.reduce((a,q)=>a+q.terminal_compatible.length,0),chunk:pending.id,current:load("Root13:q9CurrentBlob")};}