function analyzeSharedWordProduct(input, prior) {
 const started=Date.now(),lim=input.limits;
 const result={schema:"p196-terminal73-shared-word-product-result-v1",status:"PARTIAL",input_prior_graph:input.prior_graph,nodes:[],edges:[],expanded_nodes:0,base_accepting_edges:[],families:[],cases:[],candidate_checks:0,graph_traversals:0,physical_replays:0,incoming_graph_regenerations:0,outgoing_standalone_queries:0,full_cycle_claim:false,native_verified:false};
 const guard=()=>{const units=2*result.nodes.length+3*result.edges.length+result.families.reduce((n,f)=>n+f.layers.reduce((a,l)=>a+l.states.length,0)+f.reachable_after22.length+12*f.prefix4_paths.length,0);if(units>lim.max_retained_units)throw Error("RETAINED_SIZE_LIMIT");if(Date.now()-started>lim.wall_ms)throw Error("WALL_LIMIT");if(result.candidate_checks>lim.max_candidate_checks)throw Error("CANDIDATE_LIMIT");if(result.graph_traversals>lim.max_graph_traversals)throw Error("TRAVERSAL_LIMIT");};
 const require=(p,s)=>{if(!p)throw Error(s);};
 const outDecode=n=>{const s=[];for(let j=0;j<8;j++)s.push((n>>j)&1);s.push(Math.floor(n/256));return s;};
 const outEncode=s=>s.slice(0,8).reduce((a,x,j)=>a+x*(2**j),0)+256*s[8];
 const outStates=Array.from({length:2560},(_,i)=>outDecode(i));
 const inputOutgoing=Array.from({length:640},()=>[]);
 const branchCache=new Map();
 function outgoingBranches(code,a,ha){
  const key=code*38+a*2+ha;if(branchCache.has(key))return branchCache.get(key);
  const s=outStates[code],found=[];
  const b=(a+s[0])%10+(a+ha)%10,c=(b+s[2])%10+s[8];
  if(a>18||b>18||c>18||Math.floor((a+ha)/10)!==s[1]){branchCache.set(key,found);return found;}
  for(let hb=0;hb<2;hb++)for(let hc=0;hc<2;hc++)for(let hd=0;hd<2;hd++){
   result.candidate_checks++;
   const d=(c+s[4])%10+(c+hc)%10;
   if(d>18||Math.floor((b+hb)/10)!==s[3]||Math.floor((c+hc)/10)!==s[5]||Math.floor((d+hd)/10)!==s[7])continue;
   const n=[Math.floor((a+s[0])/10),ha,Math.floor((b+s[2])/10),hb,Math.floor((c+s[4])/10),hc,Math.floor((d+s[6])/10),hd,(b+hb)%10];
   if(n.slice(0,8).some(x=>x>1)||n[8]>9)continue;
   found.push({code:outEncode(n),letters:[b,c,d]});
  }
  branchCache.set(key,found);return found;
 }
 function prefixLetter(i,a,b,c,d){return i===0?a===11&&b===4&&c===10&&d===1:i===1?a===12&&(b===6||b===15)&&c===10&&d===2:i===2?a>=11&&a<=18:true;}
 const nodeMap=new Map(),adj=[];
 function node(i,o){
  const key=i*2560+o,s=prior.states[i],t=outStates[o];
  require(s[4]===t[0]&&s[5]===t[1],"SHARED_CUT_MISMATCH");
  if(nodeMap.has(key))return nodeMap.get(key);
  require(result.nodes.length<lim.max_product_states,"NODE_LIMIT");
  const id=result.nodes.length;result.nodes.push([i,o]);nodeMap.set(key,id);adj.push([]);return id;
 }
 function terminal(o,b){
  const s=outStates[o],c=b.scalar_carries,d=b.scalar_digits,t=b.scalar_tails;
  return s.slice(0,8).every((x,j)=>x===c[Math.floor(j/2)])&&2*d[0]===t[1]&&d[1]+s[8]===t[2]&&2*d[2]===t[3];
 }
 const internalFamilies=[];
 function materialize(f,root,graphSteps,ending){
  const prefix=f.prefixPaths.get(root),first=prior.first_transitions[prefix.first];
  const incomingRefs=[[0,prefix.first]],outCodes=[f.initialOutgoing];
  const eids=[];
  for(const p of prefix.steps){eids.push(p.incoming);outCodes.push(p.outgoing);}
  for(const gid of graphSteps){const g=result.edges[gid];eids.push(g[2]);outCodes.push(result.nodes[g[1]][1]);}
  const last=result.edges[ending.product_edge];eids.push(last[2]);outCodes.push(result.nodes[last[1]][1]);outCodes.push(ending.final_outgoing);
  for(const eid of eids)incomingRefs.push([1,eid]);
  const incomingRecords=[first,...eids.map(i=>prior.transitions[i])];
  const A=incomingRecords.map(e=>e[2]),B=incomingRecords.map(e=>e[3]),C=incomingRecords.slice(1).map(e=>e[4]).concat([ending.last_C]);
  const D=[],E=[],F=[];
  for(let i=0;i<C.length;i++){
   const s=outStates[outCodes[i]],n=outStates[outCodes[i+1]],a=C[i];
   const b=(a+s[0])%10+(a+n[1])%10,c=(b+s[2])%10+s[8],d=(c+s[4])%10+(c+n[5])%10;
   D.push(b);E.push(c);F.push(d);
  }
  const W=A.length;require([B,C,D,E,F].every(q=>q.length===W)&&outCodes.length===W+1,"WITNESS_LENGTH");
  require(W>=input.minimum_width,"WITNESS_TOO_SHORT");
  return{width:W,rows:{Q71:A,Q72:B,Q73:C,Q74:D,Q75:E,Q76:F},incoming_refs:incomingRefs,outgoing_codes:outCodes,product_edges:graphSteps.concat([ending.product_edge]),final_closure:ending,qualification:"Exact local six-row synchronized relation witness only; no full240-cycle, weighted budget, or ordinary196 realization."};
 }
 try{
  require(input.minimum_width===23&&input.cases.length===48&&prior.states.length===640&&prior.transitions.length===12160&&prior.first_transitions.length===2,"FIXED_SCOPE");
  require(input.incoming_state_count===640&&input.outgoing_state_count===2560&&lim.max_product_states===409600,"STATE_SCOPE");
  require(prior.status==="COMPLETE"||prior.status==="EXACT_ALL_CASES_COMPLETE","PRIOR_RESULT_STATUS");
  for(let eid=0;eid<prior.transitions.length;eid++)inputOutgoing[prior.transitions[eid][0]].push(eid);
  const baseOut=new Map(input.outgoing_bases.map(x=>[x.base,x]));
  const familyMap=new Map();
  for(const c of input.cases){
   const ob=baseOut.get(c.base),ib=input.incoming_bases.find(x=>x.base===c.base);
   require(ob&&ib,"BASE_SCOPE");
   require(ob.initial[0]===ib.low_inlets[2]&&ob.initial[1]===ib.high_exits[2],"BASE_SHARED_PORTS");
   require(ob.scalar_tails[0]===ib.scalar_tails[2]&&ob.scalar_carries[0]===ib.scalar_carries[2],"BASE_SHARED_SCALAR");
   const familyKey=JSON.stringify([c.prefixA,c.prefixB,c.prefixC,ob.initial,ib.low_inlets,ib.high_exits]);
   if(!familyMap.has(familyKey)){
    const initialOutgoing=outEncode(ob.initial);let paths=new Map();
    for(let fi=0;fi<prior.first_transitions.length;fi++){
     const e=prior.first_transitions[fi],s=prior.states[e[0]],n=prior.states[e[1]];
     if(e[2]!==c.prefixA[0]||e[3]!==c.prefixB[0]||e[4]!==-1)continue;
     require([s[0],s[2],s[4]].every((x,j)=>x===ib.low_inlets[j])&&[s[1],s[3],s[5]].every((x,j)=>x===ib.high_exits[j]),"FIRST_PORTS");
     require(n[4]===ob.initial[0]&&n[5]===ob.initial[1],"FIRST_NO_EMISSION");
     paths.set(e[1]*2560+initialOutgoing,{incomingState:e[1],outgoingState:initialOutgoing,first:fi,steps:[]});
    }
    const prefixCounts=[paths.size];
    for(let i=1;i<4;i++){
     const next=new Map();
     for(const p of paths.values())for(const eid of inputOutgoing[p.incomingState]){
      const e=prior.transitions[eid],n=prior.states[e[1]];
      if(i<3&&(e[2]!==c.prefixA[i]||e[3]!==c.prefixB[i]))continue;
      if(e[4]!==c.prefixC[i-1])continue;
      for(const o of outgoingBranches(p.outgoingState,e[4],n[5])){
       const s=outStates[o.code];
       if(s[0]!==n[4]||s[1]!==n[5]||!prefixLetter(i-1,e[4],...o.letters))continue;
       const k=e[1]*2560+o.code;
       if(!next.has(k))next.set(k,{incomingState:e[1],outgoingState:o.code,first:p.first,steps:p.steps.concat([{incoming:eid,outgoing:o.code}])});
      }
     }
     paths=next;prefixCounts.push(paths.size);
    }
    const id=internalFamilies.length,prefixPaths=new Map();
    for(const p of paths.values())prefixPaths.set(node(p.incomingState,p.outgoingState),p);
    const f={id,prefixA:c.prefixA,prefixB:c.prefixB,prefixC:c.prefixC,initialOutgoing,prefixPaths,prefixCounts,layers:[],parents:[],reachable:[],closureParents:new Map()};
    internalFamilies.push(f);familyMap.set(familyKey,id);
    result.families.push({id,prefixA:c.prefixA,prefixB:c.prefixB,prefixC:c.prefixC,initial_outgoing:initialOutgoing,prefix_counts:prefixCounts,prefix4_paths:[...prefixPaths].map(([node,p])=>({node,first:p.first,steps:p.steps})),layers:[],reachable_after22:[],exact_closure:false});
   }
   result.cases.push({id:c.id,base:c.base,family:familyMap.get(familyKey),status:"PENDING",minimum_width:23,witness:null});
  }
  for(let id=0;id<result.nodes.length;id++){
   if(id%64===0)guard();const [sid,oid]=result.nodes[id];
   for(const eid of inputOutgoing[sid]){
    const e=prior.transitions[eid],n=prior.states[e[1]];
    for(const o of outgoingBranches(oid,e[4],n[5])){
     const s=outStates[o.code];if(s[0]!==n[4]||s[1]!==n[5])continue;
     const target=node(e[1],o.code),gi=result.edges.length;
     require(gi<lim.max_product_edges,"EDGE_LIMIT");
     result.edges.push([id,target,eid]);adj[id].push(gi);
    }
   }
   result.expanded_nodes=id+1;
  }
  guard();
  for(const ob of input.outgoing_bases){
   const oldEnd=prior.base_endings.find(x=>x.base===ob.base);
   require(oldEnd,"MISSING_BASE_ENDINGS");
   const oldMap=new Map(oldEnd.terminal_edges.map(x=>[x.edge,x.closure])),accepts=[];
   for(let gid=0;gid<result.edges.length;gid++){
    if(gid%2048===0)guard();
    const g=result.edges[gid],cl=oldMap.get(g[2]);if(!cl)continue;
    const [ii,oo]=result.nodes[g[1]],ins=prior.states[ii];
    require(ins[4]===outStates[oo][0]&&ins[5]===outStates[oo][1],"FINAL_PRE_SHARED_CUT");
    for(const o of outgoingBranches(oo,cl.last_C,ob.scalar_carries[0])){
     const n=outStates[o.code];
     if(n[0]!==ob.scalar_carries[0]||!terminal(o.code,ob)||cl.last_C!==ob.scalar_tails[0]||o.letters.some((x,j)=>x!==ob.scalar_tails[j+1]))continue;
     accepts.push({from:g[0],product_edge:gid,final_outgoing:o.code,last_C:cl.last_C,prior_closure:cl});
    }
   }
   result.base_accepting_edges.push({base:ob.base,edges:accepts});
  }
  for(const f of internalFamilies){
   const rf=result.families[f.id];let current=new Map([...f.prefixPaths.keys()].map(id=>[id,null]));f.parents=[current];rf.layers.push({width:4,states:[...current.keys()].sort((a,b)=>a-b)});
   for(let width=5;width<=22;width++){
    const next=new Map();
    for(const id of current.keys())for(const gid of adj[id]){result.graph_traversals++;const to=result.edges[gid][1];if(!next.has(to))next.set(to,{from:id,edge:gid});}
    current=next;f.parents.push(current);rf.layers.push({width,states:[...current.keys()].sort((a,b)=>a-b)});guard();
   }
   const reached=new Map([...current.keys()].map(id=>[id,null])),queue=[...reached.keys()];
   for(let j=0;j<queue.length;j++){
    const id=queue[j];for(const gid of adj[id]){result.graph_traversals++;const to=result.edges[gid][1];if(!reached.has(to)){reached.set(to,{from:id,edge:gid});queue.push(to);}}
    if(j%256===0)guard();
   }
   f.closureParents=reached;f.reachable=queue;
   rf.reachable_after22=[...queue].sort((a,b)=>a-b);rf.exact_closure=true;
   for(const c of result.cases.filter(x=>x.family===f.id)){
    const accepting=result.base_accepting_edges.find(x=>x.base===c.base).edges;
    const end=accepting.find(e=>reached.has(e.from));
    if(!end){c.status="COMPUTATIONAL_EMPTY_FOR_EVERY_WIDTH_AT_LEAST23";continue;}
    let here=end.from,extension=[];
    while(reached.get(here)!==null){const p=reached.get(here);require(p,"MISSING_CLOSURE_PARENT");extension.push(p.edge);here=p.from;}
    extension.reverse();const stem=[];
    for(let j=f.parents.length-1;j>0;j--){const p=f.parents[j].get(here);require(p,"MISSING_LAYER_PARENT");stem.push(p.edge);here=p.from;}
    stem.reverse();c.witness=materialize(f,here,stem.concat(extension),end);
    c.status="LOCAL_SHARED_WORD_WITNESS_AT_WIDTH_AT_LEAST23";
   }
   guard();
  }
  result.status="COMPLETE_EXACT_FINITE_RELATION_ANALYSIS";
 }catch(error){result.error=String(error);result.status="PARTIAL_BOUND_OR_ERROR_PRESERVED";}
 result.summary={nodes:result.nodes.length,edges:result.edges.length,expanded:result.expanded_nodes,families:result.families.length,cases:result.cases.length,empty_cases:result.cases.filter(c=>c.status==="COMPUTATIONAL_EMPTY_FOR_EVERY_WIDTH_AT_LEAST23").map(c=>c.id),witness_cases:result.cases.filter(c=>c.witness).map(c=>c.id),pending_cases:result.cases.filter(c=>c.status==="PENDING").map(c=>c.id),branch_cache_entries:branchCache.size,candidate_checks:result.candidate_checks,graph_traversals:result.graph_traversals,elapsed_ms:Date.now()-started,native_verified:false,full_cycle_claim:false};
 return result;
}
