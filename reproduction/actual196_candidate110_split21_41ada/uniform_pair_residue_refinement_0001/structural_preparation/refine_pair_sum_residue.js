function refineWithPairSumResidue(base, savedOldChains, savedNewWitness) {
  const modulus = 9, prefixResidue = xs => xs.reduce((a, q) => (a + q) % modulus, 0);
  const terminalResidue = (r,c) => (r + (c === null ? 0 : c / 2)) % modulus;
  function link(left, right) {
    if (left.center !== right.center) throw Error("Terminal-slot distinction lost");
    const a = prefixResidue(left.pairs), b = prefixResidue(right.pairs);
    return {left,right,left_residue:a,right_residue:b,separated:a!==b};
  }
  const oldChains = savedOldChains.map(c => {
    const links = c.aliases.map(a => link(a.left,a.right));
    return {forbidden_slot:c.forbidden_slot,depth:c.depth,links,cut:links.some(a=>a.separated)};
  });
  const currentLinks = savedNewWitness.aliasLinks.map(a => link(a.acceptedWord,a.physicalInput));
  const ids = new Map(), statePairs = [], transitions = [];
  function add(a,r) {
    const key = a * modulus + r;
    if (ids.has(key)) return ids.get(key);
    const i=statePairs.length; ids.set(key,i);statePairs.push([a,r]);return i;
  }
  add(0,0);
  for(let i=0;i<statePairs.length;i++) {
    const [a,r]=statePairs[i];
    transitions.push(Array.from({length:19},(_,q)=>add(base.transitions[a][q],(r+q)%modulus)));
  }
  const terminalResidues = Array.from({length:9},(_,r)=>Array.from({length:11},(_,k)=>terminalResidue(r,k===0?null:2*(k-1))));
  const unitMasks = terminalResidues.map(row=>row.reduce((m,r,k)=>m|(r%3===0?0:1<<k),0));
  const bad = savedNewWitness.badWord;
  return {
    schema:"uniform-pair-sum-residue-refinement-v1",
    status:"NEW_TRANSITION_SKELETON_FINALS_UNSET",
    modulus,base_states:base.states,
    terminal_residues:terminalResidues,unit_terminal_masks:unitMasks,
    old_59_state_chains:oldChains,
    old_chains_cut:oldChains.filter(c=>c.cut).length,
    old_chains_uncut:oldChains.filter(c=>!c.cut).length,
    current_3433_state_witness_links:currentLinks,
    current_witness_cut:currentLinks.some(a=>a.separated),
    current_bad_word_residue:{word:bad,residue:terminalResidue(prefixResidue(bad.pairs),bad.center),unit_allowed:terminalResidue(prefixResidue(bad.pairs),bad.center)%3!==0},
    new_partition:{base_states:base.states,states:statePairs.length,state_pairs:statePairs,transitions,finals:null},
    interpretation:"Uniform pair-prefix sum modulo9. Center coefficients are halved exactly once. The eleven terminal slots remain separate. Existing ordinary-orbit residue laws are retained as prior results, not reproved. A global folded-word correspondence is not inferred merely from this computation.",
    old_physical_evaluations:0,old_product_replays:0,old_preimage_replays:0,compiler:0,P196:"UNRESOLVED"
  };
}