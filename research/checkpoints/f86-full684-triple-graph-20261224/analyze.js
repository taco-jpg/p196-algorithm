"use strict";
const N=6859, PERIOD=684, TABLE=228, CUT=2;
function validate(input) {
  if(input.period!==PERIOD || input.transition_table_period!==TABLE ||
     input.cut!==CUT || input.coefficient_bound!==18 ||
     input.source_inspected_cells!==4 || input.state_cells!==3 ||
     input.phaseWords.length!==114 || input.frames.length!==76 ||
     JSON.stringify(input.root_pairs)!=="[[4,6],[4,15],[13,6],[13,15]]")
    throw Error("Frozen input mismatch");
  for(const row of input.phaseWords)
    if(row.length!==3 || row.some(x=>!Number.isInteger(x)||x<0||x>18))
      throw Error("Invalid bulk cell");
  for(const f of input.frames)
    if(![0,1].includes(f.highLeftLength)||![0,1].includes(f.targetLeftLength))
      throw Error("Invalid frame length");
}
const encode=(a,b,c)=>361*a+19*b+c;
const decode=u=>[Math.floor(u/361),Math.floor(u/19)%19,u%19];
const cell=(input,t,s)=>input.phaseWords[t%114][s%3];
const word=(input,t)=>[cell(input,t,CUT),cell(input,t,CUT+1),cell(input,t,CUT+2)];
function geometry(input,t) {
  const w=word(input,t),f=input.frames[t%76],target=word(input,t+1);
  if(f.targetLeftLength)target.unshift(cell(input,t+1,CUT+2));
  return {w,f,target};
}
/* Direct seven-source-cell prefixFrame evaluation. */
function directTarget(g,a,b,c,d,e) {
  const p=g.w.concat([a,b,c,d]),lo=Array(7),hi=Array(7);
  let carry=Math.floor(g.w[2]/10);
  for(let i=0;i<7;i++){const z=p[i]+carry;lo[i]=z%10;carry=Math.floor(z/10);}
  carry=e;
  for(let i=6;i>=0;i--){const z=p[i]+carry;hi[i]=z%10;carry=Math.floor(z/10);}
  if(g.f.highLeftLength)hi.unshift((g.w[2]+Math.floor(g.w[0]/10))%10);
  const out=lo.map((x,i)=>x+hi[i]);
  for(let i=0;i<g.target.length;i++)if(out[i]!==g.target[i])return null;
  const next=out.slice(g.target.length,g.target.length+3);
  if(next.length!==3 || next.some(x=>!Number.isInteger(x)||x<0||x>18))return null;
  return encode(next[0],next[1],next[2]);
}
function buildChunk(input,start,end) {
  validate(input);
  if(!Number.isInteger(start)||!Number.isInteger(end)||start<0||end>TABLE||
      end-start!==38||start%38!==0)throw Error("Invalid frozen chunk");
  const graph=[],stats=[];let localAssignments=0,bulkControls=0;
  for(let t=start;t<end;t++) {
    const g=geometry(input,t),layer=Array(N);let edges=0;
    for(let a=0;a<19;a++)for(let b=0;b<19;b++)for(let c=0;c<19;c++) {
      const outputs=new Map();
      for(let d=0;d<19;d++)for(let e=0;e<2;e++) {
        localAssignments++;
        const v=directTarget(g,a,b,c,d,e);
        if(v!==null&&!outputs.has(v))outputs.set(v,2*d+e);
      }
      layer[encode(a,b,c)]=Array.from(outputs,([v,de])=>38*v+de).sort((x,y)=>x-y);
      edges+=layer[encode(a,b,c)].length;
    }
    const u=encode(...word(input,t)),v=encode(...word(input,t+1));
    if(!layer[u].some(q=>Math.floor(q/38)===v))throw Error("Bulk control failed at "+t);
    bulkControls++;graph.push(layer);stats.push({phase:t,edges});
  }
  return {schema:"p196-full684-triple-prefix-transition-chunk-v1",start,end,
    local_assignments:localAssignments,bulk_positive_controls:bulkControls,
    packed_edge:"38*target_code+2*fourth_source_coefficient+suffix_carry",
    state_code:"361*a+19*b+c",stats,graph};
}
function analyze(input,chunks) {
  validate(input);
  if(chunks.length!==6)throw Error("Exactly six retained chunks required");
  const graph=[];let assignments=0,controls=0;
  for(let i=0;i<6;i++){
    const c=chunks[i];
    if(c.start!==38*i||c.end!==38*(i+1)||c.graph.length!==38||
        c.local_assignments!==38*N*38||c.bulk_positive_controls!==38)
      throw Error("Retained chunk mismatch");
    for(const layer of c.graph) {
      if(layer.length!==N)throw Error("Bad retained graph shape");
      graph.push(layer);
    }
    assignments+=c.local_assignments;controls+=c.bulk_positive_controls;
  }
  const rootCodes=[];
  for(const [a,b] of input.root_pairs)for(let c=0;c<19;c++)rootCodes.push(encode(a,b,c));
  const rootBits=rootCodes.map((_,i)=>1n<<BigInt(i));
  const initial=new Map(rootCodes.map((u,i)=>[u,rootBits[i]])),forward=[initial];
  for(let t=0;t<PERIOD;t++){
    const next=new Map(),layer=graph[t%TABLE];
    for(const [u,mask] of forward[t])for(const q of layer[u]){
      const v=Math.floor(q/38);next.set(v,(next.get(v)||0n)|mask);
    }
    forward.push(next);
  }
  const roots=rootCodes.filter((u,i)=>((forward[PERIOD].get(u)||0n)&rootBits[i])!==0n);
  let backward=initial;const support=Array(PERIOD),supportMaps=Array(PERIOD);
  for(let t=PERIOD-1;t>=0;t--){
    const previous=new Map(),supported=new Map(),layer=graph[t%TABLE];
    for(let u=0;u<N;u++){
      let mask=0n;for(const q of layer[u])mask|=backward.get(Math.floor(q/38))||0n;
      if(mask)previous.set(u,mask);
      const joint=(forward[t].get(u)||0n)&mask;
      if(joint)supported.set(u,joint);
    }
    supportMaps[t]=supported;support[t]=Array.from(supported,([u,mask])=>[u,mask.toString(16)]);
    backward=previous;
  }
  const rootSupport=Array.from(supportMaps[0].keys());
  if(JSON.stringify(roots.slice().sort((a,b)=>a-b))!==JSON.stringify(rootSupport.slice().sort((a,b)=>a-b)))
    throw Error("Forward/backward root disagreement");
  const nonbulkHeadRows=[],nonbulkTripleRows=[];
  for(let t=0;t<PERIOD;t++){
    const bulk=word(input,t),bulkCode=encode(...bulk);
    if(Array.from(supportMaps[t].keys()).some(u=>Math.floor(u/361)!==bulk[0]))nonbulkHeadRows.push(t);
    if(Array.from(supportMaps[t].keys()).some(u=>u!==bulkCode))nonbulkTripleRows.push(t);
  }
  let witness=null;
  if(roots.length){
    let anchorRow=0,anchorState=roots[0];
    const row=nonbulkHeadRows.length?nonbulkHeadRows[0]:
      (nonbulkTripleRows.length?nonbulkTripleRows[0]:0);
    const bulk=word(input,row);
    const alternative=Array.from(supportMaps[row].keys()).find(u=>
      nonbulkHeadRows.length?Math.floor(u/361)!==bulk[0]:u!==encode(...bulk));
    if(alternative!==undefined){anchorRow=row;anchorState=alternative;}
    const anchorMask=supportMaps[anchorRow].get(anchorState);
    let rootIndex=0;while((anchorMask&rootBits[rootIndex])===0n)rootIndex++;
    const bit=rootBits[rootIndex],root=rootCodes[rootIndex],vertices=Array(PERIOD+1);
    vertices[anchorRow]=anchorState;
    for(let t=anchorRow-1;t>=0;t--){
      const target=vertices[t+1],layer=graph[t%TABLE];let found=false;
      for(const [u,mask] of forward[t])if(mask&bit){
        if(layer[u].some(q=>Math.floor(q/38)===target)){vertices[t]=u;found=true;break;}
      }
      if(!found)throw Error("Prefix witness recovery failed");
    }
    if(vertices[0]!==root)throw Error("Wrong witness root");
    for(let t=anchorRow;t<PERIOD;t++){
      const layer=graph[t%TABLE],q=layer[vertices[t]].find(q=>{
        const v=Math.floor(q/38);
        return t+1===PERIOD?v===root:((supportMaps[t+1].get(v)||0n)&bit)!==0n;
      });
      if(q===undefined)throw Error("Suffix witness recovery failed");
      vertices[t+1]=Math.floor(q/38);
    }
    const rows=[];
    for(let t=0;t<PERIOD;t++){
      const u=vertices[t],v=vertices[t+1],q=graph[t%TABLE][u].find(q=>Math.floor(q/38)===v);
      if(q===undefined)throw Error("Missing retained witness edge");
      const de=q%38,d=Math.floor(de/2),e=de%2,[a,b,c]=decode(u);
      if(directTarget(geometry(input,t),a,b,c,d,e)!==v)throw Error("Literal edge check failed");
      rows.push([a,b,c,d,e]);
    }
    witness={root:decode(root),anchor_row:anchorRow,anchor_state:decode(anchorState),
      rows,closing_target:decode(vertices[PERIOD]),literal_edge_checks:PERIOD,
      actual_closure:vertices[PERIOD]===vertices[0],physical_cap:false};
  }
  return {schema:"p196-full684-triple-prefix-analysis-v1",status:"COMPLETED_NECESSARY_ABSTRACT_GRAPH",
    cut:CUT,period:PERIOD,transition_table_period:TABLE,independent_actual_rows:PERIOD,
    local_assignments:assignments,bulk_positive_controls:controls,
    root_filter_pairs:input.root_pairs,root_triples:roots.map(decode),
    root_mask_bit_order:rootCodes.map(decode),supported_state_root_masks:support,
    nonbulk_head_rows:nonbulkHeadRows,nonbulk_triple_rows:nonbulkTripleRows,
    all_actual_row_heads_forced_to_bulk:nonbulkHeadRows.length===0,
    all_actual_row_triples_forced_to_bulk:nonbulkTripleRows.length===0,
    adjacency_unique_edges:graph.reduce((sum,g)=>sum+g.reduce((n,row)=>n+row.length,0),0),
    witness,whole_cap_query:false,finite_width_bound_assumed:false,source_width_requirement:4,
    Lean_compiled:false,P196_resolved:false,
    limits:["Necessary finite-prefix model only; a supported cycle is not a physical cap.",
      "The root-pair filter is an accepted necessary condition on original physical684 caps.",
      "All684 row variables and the actual683-to0 edge remain distinct.",
      "Native results require a compiling Lean bridge and kernel certificate before theorem claims."]};
}
return {buildChunk,analyze};