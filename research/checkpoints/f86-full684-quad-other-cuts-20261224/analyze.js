"use strict";
return function configure(config) {
const CUT=config.cut, EXPECTED_PAIRS=JSON.stringify(config.root_pairs);
if(![0,1].includes(CUT)||config.root_pairs.length!==(CUT===0?27:62))throw Error("Only reserved remaining cuts0 and1 are allowed");
const PERIOD=684, TABLE=228, N=130321;
const encode=q=>q.reduce((a,b)=>19*a+b,0);
function decode(u){const q=Array(4);for(let i=3;i>=0;i--){q[i]=u%19;u=Math.floor(u/19);}return q;}
const cell=(input,t,s)=>input.phaseWords[t%114][s%3];
const word=(input,t)=>[cell(input,t,CUT),cell(input,t,CUT+1),cell(input,t,CUT+2)];
const bulkState=(input,t)=>[cell(input,t,CUT),cell(input,t,CUT+1),cell(input,t,CUT+2),cell(input,t,CUT+3)];
function validate(input) {
  if(input.period!==PERIOD||input.transition_table_period!==TABLE||input.cut!==CUT||
     input.state_cells!==4||input.source_inspected_cells!==5||input.coefficient_bound!==18||
     input.phaseWords.length!==114||input.frames.length!==76||
     JSON.stringify(input.root_pairs)!==EXPECTED_PAIRS||
     input.max_new_states_per_chunk!==40000||input.max_completed_rows_per_chunk!==76)
    throw Error("Frozen quadruple input mismatch");
}
function roots(input){
  const out=[];for(const [a,b] of input.root_pairs)for(let c=0;c<19;c++)for(let d=0;d<19;d++)out.push(encode([a,b,c,d]));
  return out;
}
function geometry(input,t){
  const w=word(input,t),f=input.frames[t%76],target=word(input,t+1);
  if(f.targetLeftLength)target.unshift(cell(input,t+1,CUT+2));
  return {w,f,target};
}
function directTarget(g,q,h,e){
  const p=g.w.concat(q,[h]),lo=Array(8),hi=Array(8);
  let carry=Math.floor(g.w[2]/10);
  for(let i=0;i<8;i++){const z=p[i]+carry;lo[i]=z%10;carry=Math.floor(z/10);}
  carry=e;
  for(let i=7;i>=0;i--){const z=p[i]+carry;hi[i]=z%10;carry=Math.floor(z/10);}
  if(g.f.highLeftLength)hi.unshift((g.w[2]+Math.floor(g.w[0]/10))%10);
  const out=lo.map((x,i)=>x+hi[i]);
  for(let i=0;i<g.target.length;i++)if(out[i]!==g.target[i])return null;
  const z=out.slice(g.target.length,g.target.length+4);
  if(z.length!==4||z.some(x=>!Number.isInteger(x)||x<0||x>18))return null;
  return encode(z);
}
function initial(input){
  validate(input);
  return {actual_row:0,cursor:0,frontier:roots(input),next_frontier:[],
    local_assignments:0,new_source_states:0,bulk_control_phases:[],done:false};
}
function advance(input,state,cache){
  validate(input);
  if(state.done||state.actual_row>=PERIOD)throw Error("Discovery is already complete");
  const start={actual_row:state.actual_row,cursor:state.cursor,local_assignments:state.local_assignments};
  const delta=[],completedFrontiers=[],newControls=[];
  let newNodes=0,completedRows=0,next=new Set(state.next_frontier),stop=false;
  while(state.actual_row<PERIOD&&!stop){
    const t=state.actual_row,phase=t%TABLE,g=geometry(input,t);
    const bucket=cache[phase]||(cache[phase]={});
    while(state.cursor<state.frontier.length){
      const u=state.frontier[state.cursor];
      if(!Object.prototype.hasOwnProperty.call(bucket,u)){
        if(newNodes>=input.max_new_states_per_chunk){stop=true;break;}
        const q=decode(u),outputs=new Map();
        for(let hidden=0;hidden<19;hidden++)for(let e=0;e<2;e++){
          const v=directTarget(g,q,hidden,e);
          if(v!==null&&!outputs.has(v))outputs.set(v,2*hidden+e);
        }
        const edges=Array.from(outputs,([v,de])=>38*v+de).sort((a,b)=>a-b);
        bucket[u]=edges;delta.push([phase,u,edges]);
        newNodes++;state.new_source_states++;state.local_assignments+=38;
        if(u===encode(bulkState(input,t))){
          if(!edges.some(z=>Math.floor(z/38)===encode(bulkState(input,t+1))))
            throw Error("Bulk control failed at phase "+phase);
          if(!state.bulk_control_phases.includes(phase)){
            state.bulk_control_phases.push(phase);newControls.push(phase);
          }
        }
      }
      for(const q of bucket[u])next.add(Math.floor(q/38));
      state.cursor++;
    }
    if(stop)break;
    completedFrontiers.push([t,state.frontier]);
    state.actual_row++;state.cursor=0;
    state.frontier=Array.from(next).sort((a,b)=>a-b);next=new Set();
    completedRows++;
    if(state.actual_row===PERIOD){
      state.done=true;completedFrontiers.push([PERIOD,state.frontier]);break;
    }
    if(completedRows>=input.max_completed_rows_per_chunk)break;
  }
  state.next_frontier=Array.from(next).sort((a,b)=>a-b);
  return {schema:"p196-full684-quad-reachable-chunk-v1",start,state_after:state,
    local_assignments_delta:state.local_assignments-start.local_assignments,
    new_source_states_delta:newNodes,completed_rows_delta:completedRows,
    new_bulk_control_phases:newControls,transition_delta:delta,
    completed_frontiers:completedFrontiers};
}
function analyze(input,state,cache,frontiers,firstRoot,lastRoot){
  validate(input);
  if(!state.done||state.actual_row!==PERIOD||frontiers.length!==PERIOD+1||
      new Set(state.bulk_control_phases).size!==TABLE)
    throw Error("Incomplete retained discovery");
  const allRoots=roots(input);
  if(!Number.isInteger(firstRoot)||!Number.isInteger(lastRoot)||firstRoot<0||lastRoot>allRoots.length||lastRoot<=firstRoot||lastRoot-firstRoot>1444)throw Error("Invalid disjoint root-label block");
  const rootCodes=allRoots.slice(firstRoot,lastRoot),bits=rootCodes.map((_,i)=>1n<<BigInt(i));
  const initialMap=new Map(rootCodes.map((u,i)=>[u,bits[i]])),forward=[initialMap];
  for(let t=0;t<PERIOD;t++){
    const next=new Map(),bucket=cache[t%TABLE];
    for(const [u,mask] of forward[t]){
      const edges=bucket[u];if(!edges)throw Error("Unretained reachable transition");
      for(const q of edges){const v=Math.floor(q/38);next.set(v,(next.get(v)||0n)|mask);}
    }
    const retainedNext=new Set(frontiers[t+1]);
    if(Array.from(next.keys()).some(v=>!retainedNext.has(v)))
      throw Error("A root-block reachable state is missing from retained discovery");
    forward.push(next);
  }
  const rootCycles=rootCodes.filter((u,i)=>((forward[PERIOD].get(u)||0n)&bits[i])!==0n);
  const support=Array(PERIOD),supportMaps=Array(PERIOD);
  let backward=initialMap;
  for(let t=PERIOD-1;t>=0;t--){
    const previous=new Map(),supported=new Map(),bucket=cache[t%TABLE];
    for(const u of frontiers[t]){
      let mask=0n;for(const q of bucket[u])mask|=backward.get(Math.floor(q/38))||0n;
      if(mask)previous.set(u,mask);
      const joint=(forward[t].get(u)||0n)&mask;if(joint)supported.set(u,joint);
    }
    supportMaps[t]=supported;support[t]=Array.from(supported,([u,m])=>[u,m.toString(16)]);
    backward=previous;
  }
  if(JSON.stringify(rootCycles.slice().sort((a,b)=>a-b))!==
      JSON.stringify(Array.from(supportMaps[0].keys()).sort((a,b)=>a-b)))
    throw Error("Root closure disagreement");
  const nonbulkHeadRows=[],nonbulkStateRows=[];
  for(let t=0;t<PERIOD;t++){
    const bulk=bulkState(input,t);
    if(Array.from(supportMaps[t].keys()).some(u=>decode(u)[0]!==bulk[0]))nonbulkHeadRows.push(t);
    if(Array.from(supportMaps[t].keys()).some(u=>u!==encode(bulk)))nonbulkStateRows.push(t);
  }
  let witness=null;
  if(rootCycles.length){
    let anchorRow=0,anchorState=rootCycles[0];
    const row=nonbulkHeadRows.length?nonbulkHeadRows[0]:(nonbulkStateRows.length?nonbulkStateRows[0]:0);
    const bulk=bulkState(input,row);
    const other=Array.from(supportMaps[row].keys()).find(u=>
      nonbulkHeadRows.length?decode(u)[0]!==bulk[0]:u!==encode(bulk));
    if(other!==undefined){anchorRow=row;anchorState=other;}
    const anchorMask=supportMaps[anchorRow].get(anchorState);let k=0;
    while((anchorMask&bits[k])===0n)k++;
    const bit=bits[k],root=rootCodes[k],vertices=Array(PERIOD+1);
    vertices[anchorRow]=anchorState;
    for(let t=anchorRow-1;t>=0;t--){
      const target=vertices[t+1],bucket=cache[t%TABLE];let found=false;
      for(const [u,mask] of forward[t])if(mask&bit){
        if(bucket[u].some(q=>Math.floor(q/38)===target)){vertices[t]=u;found=true;break;}
      }
      if(!found)throw Error("Prefix witness recovery failed");
    }
    if(vertices[0]!==root)throw Error("Wrong recovered root");
    for(let t=anchorRow;t<PERIOD;t++){
      const q=cache[t%TABLE][vertices[t]].find(q=>{
        const v=Math.floor(q/38);
        return t+1===PERIOD?v===root:((supportMaps[t+1].get(v)||0n)&bit)!==0n;
      });
      if(q===undefined)throw Error("Suffix witness recovery failed");
      vertices[t+1]=Math.floor(q/38);
    }
    const rows=[];
    for(let t=0;t<PERIOD;t++){
      const u=vertices[t],v=vertices[t+1],packed=cache[t%TABLE][u].find(q=>Math.floor(q/38)===v);
      if(packed===undefined)throw Error("Missing witness edge");
      const de=packed%38,hidden=Math.floor(de/2),e=de%2,q=decode(u);
      if(directTarget(geometry(input,t),q,hidden,e)!==v)throw Error("Literal edge verification failed");
      rows.push(q.concat([hidden,e]));
    }
    witness={root:decode(root),anchor_row:anchorRow,anchor_state:decode(anchorState),rows,
      closing_target:decode(vertices[PERIOD]),literal_edge_checks:PERIOD,
      actual_closure:vertices[PERIOD]===vertices[0],physical_cap:false};
  }
  return {schema:"p196-full684-quad-prefix-root-block-analysis-v1",status:"COMPLETE_NECESSARY_REACHABLE_GRAPH",
    cut:CUT,period:PERIOD,transition_table_period:TABLE,independent_actual_rows:PERIOD,
    root_filter_pairs:input.root_pairs,initial_root_count:rootCodes.length,all_initial_root_count:allRoots.length,
    root_block_start:firstRoot,root_block_end:lastRoot,
    local_assignments:state.local_assignments,distinct_reachable_source_states:state.new_source_states,
    bulk_positive_controls:state.bulk_control_phases.length,
    root_states:rootCycles.map(decode),root_mask_bit_order:rootCodes.map(decode),
    supported_state_root_masks:support,nonbulk_head_rows:nonbulkHeadRows,
    nonbulk_state_rows:nonbulkStateRows,
    all_actual_row_heads_forced_to_bulk:nonbulkHeadRows.length===0,
    all_actual_row_states_forced_to_bulk:nonbulkStateRows.length===0,
    adjacency_unique_edges:cache.reduce((sum,b)=>sum+Object.values(b||{}).reduce((n,e)=>n+e.length,0),0),
    witness,whole_cap_query:false,finite_width_bound_assumed:false,source_width_requirement:5,
    Lean_compiled:false,P196_resolved:false,
    limits:["Necessary four-coefficient prefix model only; a graph cycle is not a physical cap.",
      "Only source states reachable from the accepted root-pair filter are enumerated. Exact frontier identities are retained.",
      "Root masks distinguish at most1444 roots in this explicit disjoint block; all684 independent rows and683-to0 are retained.",
      "Hidden fifth coefficients and actual suffix carries are independent edge witnesses.",
      "Native closure results require a compiling Lean certificate before theorem claims."]};
}
return {initial,advance,analyze};

};
