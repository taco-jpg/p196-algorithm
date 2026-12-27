function compareRolling32TupleTransport(codecSource,transportSource,restoreSource) {
  const slots=Function("return ("+codecSource+");")()(1158929494060800);
  const transport=Function("return ("+transportSource+");")()(slots);
  const restore=Function("return ("+restoreSource+");")();
  const N=slots.states;
  const header={schema:"sparse-rolling32-tuple-focused385-length-three-Horn-frontier-v1",
    states:N,seedSlot:slots.make(0,0),slotEncoding:"state,centerSlot",
    slotCountDecimal:"12748224434668800",status:"SYNTHETIC_COMPONENT_TEST_ONLY"};
  const base={...header,queue:["0,0,0"],parent:[-1],parentEdge:[-1],
    implications:[],forced:[slots.make(0,0)],forceParent:[-1],forceEdge:[-1]};
  const append={queue:["45,"+(N-1)+","+(N-2)],parent:[0],parentEdge:[871],
    implications:[{from:slots.make(N-1,10),to:slots.make(N-2,1),productIndex:1,terminalIndex:250}],
    forced:[slots.make(N-1,10),slots.make(N-2,1)],forceParent:[0,1],forceEdge:[0,0]};
  const delta={schema:"sparse-rolling32-tuple-focused385-length-three-Horn-append-checkpoint-v1",
    baseLengths:Object.fromEntries(Object.keys(append).map(k=>[k,base[k].length])),append,
    header:{...header,batches:1}};
  const full={...base};
  for(const k of Object.keys(append))full[k]=base[k].concat(append[k]);
  Object.assign(full,delta.header);
  const records=[];
  for(const [name,body]of[["state",full],["delta",delta]])for(const LF of[false,true]){
    const raw=JSON.stringify(body)+(LF?"\n":"");
    const packed=transport.packRolling32Checkpoint(raw);
    const restored=transport.unpackRolling32Checkpoint(packed);
    if(restored!==raw)throw Error("Transport exact round trip "+name+"/"+LF);
    records.push({name,finalLF:LF,exact:true,raw,packed});
  }
  const restored=restore(JSON.stringify(base)+"\n",JSON.stringify(delta)+"\n");
  if(restored!==JSON.stringify(full)+"\n")throw Error("Exact new tuple delta application");
  return {schema:"P196_ROLLING32_COMPONENT_TRANSPORT_COMPARISON_V1",
    synthetic_component_test_only:true,records,delta_application_exact:true,
    state_boundary:N-1,center_boundary:10,old_search_executions:0,
    new_candidate_constructor_executions:0,new_candidate_search_executions:0,
    physical_evaluations:0,Lean_compiler_executions:0,all_pass:true};
}