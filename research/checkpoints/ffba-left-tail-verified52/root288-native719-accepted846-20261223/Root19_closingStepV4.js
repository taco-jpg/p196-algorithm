async function closingStep(limit,tools,store,load,H,J,U,put){
 const plan=load("Root19:closingPlan"),cur=load("Root19:closingCurrent");
 if(!plan||!cur||cur.completed>=plan.inputs.length)throw Error("Closing cursor");
 if(load("Root19:closingPending"))throw Error("Unsaved closing batch");
 const engine=new Function("return ("+load("R15:engineText")+")")()(load("Root19:closingNodes")||[]);
 const traverse=new Function("return ("+load("R15:endpointsText")+")")();
 const check=new Function("return ("+load("R15:checkerText")+")")();
 const start=cur.completed,end=Math.min(plan.inputs.length,start+limit),nodeStart=engine.nodes.length,queries=[];
 for(let i=start;i<end;i++){
  const Y=plan.inputs[i];
  if(Y.length!==10||Y.some(x=>!Number.isInteger(x)||x<0||x>18))throw Error("Closing input domain");
  const cover=plan.certified_prefix_covers.find(c=>c.prefix.every((x,j)=>Y[j]===x));
  if(cover){
   queries.push({index:i,epoch:cur.epoch,Y,certificate:{kind:"accepted-arbitrary-suffix-terminal-cover",ordinal:cover.ordinal,source:cover.source,core:plan.accepted_core,theorem:cover.theorem,parameters:cover.parameters,short_tail:Y.slice(cover.prefix.length,9),long_tail:Y.slice(cover.prefix.length)},short_roots:null,long_roots:null,short_raw_count:null,long_raw_count:null,short_unique_count:null,long_unique_count:null,short_terminal_rows:[],long_terminal_rows:[],short_possible_rows:null,short_filtered_possible_rows:[],long_possible_rows:[],base_keep_pair00:null,filtered_keep_pair00:false,keep_other_pairs:false});
   continue;
  }
  const roots10=[engine.pp(Y,[],0,1,0,0,3),engine.pp(Y,[],0,1,0,1,4)];
  function rows(roots){const map=new Map();for(const root of roots)for(const row of traverse(engine.nodes,root))map.set(JSON.stringify(row),row);return[...map.values()];}
  const long=rows(roots10);
  for(const row of long)if(row[0].length!==10||row[0].some(x=>!Number.isInteger(x)||x<0||x>18)||![0,1].includes(row[1])||![0,1].includes(row[2]))throw Error("Closing endpoint domain");
  const longTerminal=long.filter(r=>check(r[0],1,r[1]));
  const longPossible=longTerminal.filter(r=>[4,8,9].includes(r[0][0]));
  queries.push({index:i,epoch:cur.epoch,Y,mode:"TEN_ONLY_NECESSARY_COVER",necessity:plan.ten_only_necessity,short_roots:null,long_roots:roots10,short_raw_count:null,long_raw_count:roots10.reduce((s,r)=>s+engine.nodes[r][8],0),short_unique_count:null,long_unique_count:long.length,short_terminal_rows:null,long_terminal_rows:longTerminal,short_possible_rows:null,short_filtered_possible_rows:null,long_possible_rows:longPossible,base_keep_pair00:null,filtered_keep_pair00:!!longPossible.length,keep_other_pairs:!!longPossible.length});
 }
 const chunk={schema:"p196-closing-ten-only-chunk/v4",status:"MIXED_COMPUTATIONAL_TEN_COVER_AND_VERIFIED_PREFIX_COVER",plan:load("Root19:closingPlanBlob"),program:load("Root19:closingStepBlob"),epoch:cur.epoch,dag_base:cur.dag_base,query_start:start,query_end:end,node_start:nodeStart,node_end:engine.nodes.length,queries,nodes:engine.nodes.slice(nodeStart)};
 store("Root19:closingPending",chunk);
 const key="Root19:closingChunk"+(cur.chunks.length+1);await put(key,JSON.stringify(chunk)+"\n",true,tools,store,load,H,J,U);
 const id=load(key+"Blob"),kept=[];for(let i=0;i<engine.nodes.length;i++)if(engine.nodes[i][0].length<=2)kept.push(i);
 const renumber=new Map(kept.map((x,i)=>[x,i])),baseNodes=kept.map(i=>{const n=engine.nodes[i];return[...n.slice(0,7),n[7].map(e=>{if(!renumber.has(e[4]))throw Error("Prune closure");return[...e.slice(0,4),renumber.get(e[4])];}),n[8]];});
 const baseKey="Root19:closingEpoch"+(cur.epoch+1)+"Base";
 await put(baseKey,JSON.stringify({schema:"p196-closing-epoch-base/v1",epoch:cur.epoch+1,input_start:end,old_node_count:engine.nodes.length,nodes:baseNodes})+"\n",true,tools,store,load,H,J,U);
 const stats={certified_empty_other:queries.filter(q=>q.certificate&&![838,840].includes(q.certificate.ordinal)).length,ten_only_computed_inputs:queries.filter(q=>!q.certificate).length,short_computation_omitted_inputs:queries.filter(q=>!q.certificate).length,certified_empty_838:queries.filter(q=>q.certificate?.ordinal===838).length,certified_empty_840:queries.filter(q=>q.certificate?.ordinal===840).length,necessary_ten_nonempty:queries.filter(q=>q.keep_other_pairs).length,inputs:queries.length,computed_inputs:queries.filter(q=>!q.certificate).length,certified_empty_inputs:queries.filter(q=>!!q.certificate).length,base_uncomputed:queries.filter(q=>q.base_keep_pair00===null).length,base_nonempty:queries.filter(q=>q.base_keep_pair00).length,filtered_nonempty:queries.filter(q=>q.filtered_keep_pair00).length,long_nonempty:queries.filter(q=>q.keep_other_pairs).length,short_rows:queries.reduce((s,q)=>s+(q.short_possible_rows?.length||0),0),short_filtered_rows:queries.reduce((s,q)=>s+(q.short_filtered_possible_rows?.length||0),0),long_rows:queries.reduce((s,q)=>s+q.long_possible_rows.length,0)};
 const totals={...cur.totals};for(const[k,v]of Object.entries(stats))totals[k]=(totals[k]||0)+v;
 const next={...cur,completed:end,epoch:cur.epoch+1,dag_base:load(baseKey+"Blob"),chunks:[...cur.chunks,{key,...id,epoch:cur.epoch,query_start:start,query_end:end,node_start:nodeStart,node_end:engine.nodes.length,stats}],epoch_bases:[...cur.epoch_bases,{key:baseKey,...load(baseKey+"Blob"),epoch:cur.epoch+1,input_start:end}],totals};
 await put("Root19:closingCurrent",next,false,tools,store,load,H,J,U);
 store("Root19:closingNodes",baseNodes);store("Root19:closingPending",null);store(key,null);store(key+"Text",null);store(baseKey,null);store(baseKey+"Text",null);
 return{completed:end,total:plan.inputs.length,stats,totals,nodes:engine.nodes.length,retained_nodes:baseNodes.length,chunk:id,current:load("Root19:closingCurrentBlob")};
}