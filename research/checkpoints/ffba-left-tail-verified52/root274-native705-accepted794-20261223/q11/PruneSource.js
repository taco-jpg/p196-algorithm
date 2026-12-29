async function pruneQ11(tools,store,load,H,J,U,put){
if(load("Root12:q11Pending"))throw Error("Pending Q11 transport");
const start=load("Root12:q11NextInput"),inputs=load("Root12:q11Plan").inputs,old=load("Root12:q11Nodes"),epoch=load("Root12:q11Epoch")+1,suffixes=new Set();
if(start>=inputs.length)throw Error("No remaining query");
for(let j=start;j<inputs.length;j++)for(let k=0;k<=inputs[j].length;k++)suffixes.add(inputs[j].slice(k).join(","));
const origin=[],map=new Map();for(let i=0;i<old.length;i++)if(suffixes.has(old[i][0].join(","))){map.set(i,origin.length);origin.push(i);}
const nodes=origin.map(i=>{const n=old[i],edges=n[7].map(e=>{if(!map.has(e[4]))throw Error("Retained child closure");return[e[0],e[1],e[2],e[3],map.get(e[4])];});return[...n.slice(0,7),edges,n[8]];});
const packet={schema:"p196-q11-memo-epoch-base/v1",status:"CACHE_REPACK_ONLY_NO_NEW_INVERSE_QUERIES",epoch,previous:load("Root12:q11CurrentBlob"),plan:load("Root12:q11PlanBlob"),input_start:start,old_node_count:old.length,retained_node_count:nodes.length,discarded_node_count:old.length-nodes.length,remaining_suffix_count:suffixes.size,origin_ids:origin,nodes,retention_rule:"Keep every old state whose target ys is a suffix of at least one remaining C input. Retain all seven state fields and row counts literally; remap only child ids through origin_ids. Every retained child is checked present.",new_inverse_queries:0};
const key="Root12:q11Epoch"+epoch+"Base",id=await put(key,JSON.stringify(packet),true,tools,store,load,H,J,U),bases=[...(load("Root12:q11EpochBases")||[]),{epoch,key,...id,input_start:start,old_node_count:old.length,retained_node_count:nodes.length}];
store("Root12:q11Nodes",nodes);store("Root12:q11Epoch",epoch);store("Root12:q11EpochBaseBlob",id);store("Root12:q11EpochBases",bases);
await put("Root12:q11Current",{...load("Root12:q11Current"),epoch,dag_base:id,epoch_bases:bases,nodes:nodes.length},false,tools,store,load,H,J,U);
return{epoch,start,old_nodes:old.length,new_nodes:nodes.length,base:id,current:load("Root12:q11CurrentBlob")};
}