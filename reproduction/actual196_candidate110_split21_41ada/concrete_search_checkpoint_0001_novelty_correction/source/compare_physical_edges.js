function compareNewPhysicalEdgesWithSaved(newEdges,savedEdges){
 const key=e=>JSON.stringify([e.input.pairs,e.input.center,e.output.pairs,e.output.center]);
 const old=new Map(savedEdges.map(e=>[key(e),e]));
 const overlap=[],fresh=[];
 newEdges.forEach((e,i)=>{const r=old.get(key(e));if(r)overlap.push({new_index:i,input:e.input,output:e.output,retained_index:r.index,retained_file:r.source_file,retained_definition:r.definition,retained_theorem:r.definition+"_valid",retained_source_git:r.source_git,retained_source_sha256:r.source_sha256});else fresh.push({new_index:i,edge:e});});
 return{schema:"new-physical-edge-novelty-against-saved-catalog-v1",new_edge_count:newEdges.length,saved_edge_count:savedEdges.length,overlap_count:overlap.length,novel_count:fresh.length,overlap,novel_edges:fresh,old_proof_replays:0,new_claim_scope:"Only edges absent from the exact 877-edge retained catalog remain newly proved physical-edge claims. Candidate-specific behavior checks on all inputs remain new."};
}