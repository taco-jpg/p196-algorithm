async function persist(tools,store,load,H,J,U,put){
const pending=load("Root14:q7Pending"),packet=pending.packet,cs=load("Root14:q7Chunks");
if(pending.phase==="computed"){
if(load("Root14:q7NextInput")!==packet.query_start)throw Error("Pending start");
const id=await put(pending.key,JSON.stringify(packet),true,tools,store,load,H,J,U);
cs.push({key:pending.key,...id,epoch:packet.epoch,query_start:packet.query_start,query_end:packet.query_end,node_start:packet.node_start,node_end:packet.node_end});
store("Root14:q7Nodes",load("Root14:q7PendingNodes"));store("Root14:q7Queries",[...load("Root14:q7Queries"),...packet.queries]);store("Root14:q7Chunks",cs);store("Root14:q7NextInput",packet.query_end);
pending.phase="chunk_saved";pending.id=id;store("Root14:q7Pending",pending);}
if(load("Root14:q7NextInput")!==packet.query_end)throw Error("Pending end");
await put("Root14:q7Current",{schema:"p196-q7-current/v2",status:"COMPUTATIONAL_ONLY_NATIVE_PENDING",epoch:load("Root14:q7Epoch"),dag_base:load("Root14:q7EpochBaseBlob")||null,epoch_bases:load("Root14:q7EpochBases")||[],plan:load("Root14:q7PlanBlob"),batch:load("Root14:q7BatchSourceBlob"),completed:packet.query_end,total:load("Root14:q7Plan").inputs.length,nodes:packet.node_end,chunks:cs},false,tools,store,load,H,J,U);
store("Root14:q7Pending",null);store("Root14:q7PendingNodes",null);
return{completed:packet.query_end,total:load("Root14:q7Plan").inputs.length,nodes:packet.node_end,surviving_queries:packet.queries.filter(q=>q.terminal_compatible.length).length,V_rows:packet.queries.reduce((a,q)=>a+q.terminal_compatible.length,0),chunk:pending.id,current:load("Root14:q7CurrentBlob")};}