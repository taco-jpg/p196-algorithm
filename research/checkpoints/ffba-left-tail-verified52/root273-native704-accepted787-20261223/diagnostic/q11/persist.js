async function persist(tools,store,load,H,J,U,put){
const pending=load("Root12:q11Pending"),packet=pending.packet,cs=load("Root12:q11Chunks");
if(pending.phase==="computed"){
if(load("Root12:q11NextInput")!==packet.query_start)throw Error("Pending start");
const id=await put(pending.key,JSON.stringify(packet),true,tools,store,load,H,J,U);
cs.push({key:pending.key,...id,epoch:packet.epoch,query_start:packet.query_start,query_end:packet.query_end,node_start:packet.node_start,node_end:packet.node_end});
store("Root12:q11Nodes",load("Root12:q11PendingNodes"));store("Root12:q11Queries",[...load("Root12:q11Queries"),...packet.queries]);store("Root12:q11Chunks",cs);store("Root12:q11NextInput",packet.query_end);
pending.phase="chunk_saved";pending.id=id;store("Root12:q11Pending",pending);}
if(load("Root12:q11NextInput")!==packet.query_end)throw Error("Pending end");
await put("Root12:q11Current",{schema:"p196-q11-current/v2",status:"COMPUTATIONAL_ONLY_NATIVE_PENDING",epoch:load("Root12:q11Epoch"),dag_base:load("Root12:q11EpochBaseBlob")||null,epoch_bases:load("Root12:q11EpochBases")||[],plan:load("Root12:q11PlanBlob"),batch:load("Root12:q11BatchSourceBlob"),completed:packet.query_end,total:load("Root12:q11Plan").inputs.length,nodes:packet.node_end,chunks:cs},false,tools,store,load,H,J,U);
store("Root12:q11Pending",null);store("Root12:q11PendingNodes",null);
return{completed:packet.query_end,total:load("Root12:q11Plan").inputs.length,nodes:packet.node_end,surviving_queries:packet.queries.filter(q=>q.terminal_compatible.length).length,D_rows:packet.queries.reduce((a,q)=>a+q.terminal_compatible.length,0),chunk:pending.id,current:load("Root12:q11CurrentBlob")};}