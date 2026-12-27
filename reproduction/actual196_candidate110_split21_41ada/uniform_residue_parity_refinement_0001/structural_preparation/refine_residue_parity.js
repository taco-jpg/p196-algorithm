function refineResidueByPairCountParity(prior, savedWitness) {
  const base=prior.new_partition, pairs=[],coordinates=[],transitions=[],ids=new Map();
  function add(a,p) {
    const key=2*a+p;
    if(ids.has(key))return ids.get(key);
    const i=pairs.length;ids.set(key,i);pairs.push([a,p]);
    coordinates.push([base.state_pairs[a][0],base.state_pairs[a][1],p]);return i;
  }
  add(0,0);
  for(let i=0;i<pairs.length;i++) {
    const [a,p]=pairs[i];
    transitions.push(Array.from({length:19},(_,q)=>add(base.transitions[a][q],1-p)));
  }
  const distinctions=savedWitness.aliasLinks.map(x=>({
    left:x.acceptedWord,right:x.physicalInput,
    left_pair_count_parity:x.acceptedWord.pairs.length%2,
    right_pair_count_parity:x.physicalInput.pairs.length%2,
    separated:x.acceptedWord.pairs.length%2!==x.physicalInput.pairs.length%2
  }));
  return {
    schema:"uniform-residue-pair-count-parity-refinement-v1",
    status:"NEW_TRANSITION_SKELETON_FINALS_UNSET",
    previous_residue_states:base.states,
    new_partition:{base_states:59,states:pairs.length,state_coordinates:coordinates,
      prior_residue_state_projection:pairs.map(p=>p[0]),transitions,finals:null},
    unit_terminal_masks:prior.unit_terminal_masks,
    terminal_residues:prior.terminal_residues,
    saved_witness_distinctions:distinctions,
    saved_witness_cut:distinctions.some(x=>x.separated),
    old_product_replays:0,old_physical_evaluations:0,old_preimage_replays:0,
    interpretation:"Preserve the exact old59-state structural coordinate and modulo9 pair-sum coordinate; add the uniform pair-count parity. This is width modulo4 together with the unchanged center-presence slot, not a time clock.",
    full_kernel_acceptance:false,P196:"UNRESOLVED"
  };
}