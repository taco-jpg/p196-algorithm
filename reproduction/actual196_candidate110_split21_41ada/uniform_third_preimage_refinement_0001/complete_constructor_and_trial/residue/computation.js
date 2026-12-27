function deriveSavedTableResiduePotential(data) {
  const modulus=9, mod=x=>((x%modulus)+modulus)%modulus;
  const outgoing=Array.from({length:data.states.length},()=>[]);
  data.edges.forEach((e,i)=>outgoing[e.source].push(i));
  const potential=Array(data.states.length).fill(null),parent=Array(data.states.length).fill(null),queue=[];
  for(const initial of [0,1]){potential[initial]=0;parent[initial]={initial:true};queue.push(initial);}
  const edgeChecks=[],conflicts=[];
  for(let j=0;j<queue.length;j++) {
    const state=queue[j];
    for(const index of outgoing[state]) {
      const e=data.edges[index],expected=mod(potential[state]+e.output-2*e.input);
      if(potential[e.target]===null){potential[e.target]=expected;parent[e.target]={state,edge:index};queue.push(e.target);}
      const row={index,source:e.source,target:e.target,input:e.input,output:e.output,
        expected,observed:potential[e.target],pass:expected===potential[e.target]};
      edgeChecks.push(row);if(!row.pass)conflicts.push(row);
    }
  }
  const terminalChecks=data.terminalRows.map((t,index)=>{
    const inputHalf=t.center===null?0:t.center/2;
    const outputHalf=t.outputCenter===null?0:t.outputCenter/2;
    const extra=t.extra===null?0:t.extra;
    const residue=potential[t.source]===null?null:mod(potential[t.source]+extra+outputHalf-2*inputHalf);
    return {index,source:t.source,center:t.center,extra:t.extra,outputCenter:t.outputCenter,
      residue,pass:residue===0};
  });
  const reached=queue.length,passed=conflicts.length===0&&terminalChecks.every(x=>x.pass)&&reached===data.states.length;
  return {schema:"saved-physical-table-residue-potential-v1",
    status:passed?"COMPUTATIONAL_EXACT_TABLE_POTENTIAL":"COMPUTATIONAL_POTENTIAL_REJECTED",
    modulus,initial_states:[0,1],potential,parent,
    edge_checks:edgeChecks,edge_failures:conflicts,
    terminal_checks:terminalChecks,terminal_failures:terminalChecks.filter(x=>!x.pass),
    reached_states:reached,edge_comparisons:edgeChecks.length,terminal_comparisons:terminalChecks.length,
    old_arithmetic_law_reproof:false,physical_step_evaluations:0,old_product_replays:0,compiler:0,
    scope:"New finite implementation correspondence for the exact saved transducer table. The already established numeric step_mod9 theorem is prior work. No all-width Lean correspondence or accepted invariant is claimed.",
    full_kernel_acceptance:false,P196:"UNRESOLVED"};
}