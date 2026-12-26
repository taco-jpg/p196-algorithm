function reviewNegativeEdges(data,flat,prior,H) {
 const ck={},C=(k,v,d)=>{if(!v)throw Error(k+":"+JSON.stringify(d));ck[k]=(ck[k]||0)+1;},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const stages=new Map(flat.map(l=>[l.phase,l])),levels=new Map(data.levels.map(l=>[l.phase,l])),priorKeys=new Map(),oldSlots=new Map(),slots=new Map(),incoming=new Set(),linkedPrior=new Map();
 for(const l of prior.levels)for(const n of l.nodes)priorKeys.set(l.phase+"/"+n.old_index+"/"+n.extra,n);
 for(const l of flat.filter(l=>23<=l.phase&&l.phase<=45)){const m=new Map();l.edges.forEach((e,i)=>m.set(2*e[0]+e[1],i));oldSlots.set(l.phase,m);}
 let newLinks=0,priorLinks=0;
 const perPhase=[];
 for(const l of data.levels.filter(l=>l.phase>22)){
  const src=levels.get(l.phase-1),old=stages.get(l.phase);let nnew=0,nprior=0;
  for(const e of l.edges){
   C("source_index",Number.isInteger(e.source)&&0<=e.source&&e.source<src.nodes.length,e);
   C("eta_bit",e.eta===0||e.eta===1,e);
   const n=src.nodes[e.source],slot=(l.phase-1)+"/"+e.source+"/"+e.eta;
   C("unique_slot",!slots.has(slot),slot);slots.set(slot,"edge");
   C("original_edge_index",Number.isInteger(e.old_edge)&&0<=e.old_edge&&e.old_edge<old.edges.length,e);
   C("exact_saved_edge",eq(old.edges[e.old_edge],[n.old_index,e.old_carry,e.target_old_index]),e);
   C("target_extra",Number.isInteger(e.target_extra)&&0<=e.target_extra&&e.target_extra<=18,e);
   const key=l.phase+"/"+e.target_old_index+"/"+e.target_extra,row=old.states[e.target_old_index].concat([e.target_extra]);
   if(e.target_kind==="new"){
    C("new_target_index",Number.isInteger(e.target)&&0<=e.target&&e.target<l.nodes.length,e);
    C("new_target_complete_row",eq(l.nodes[e.target],{old_index:e.target_old_index,extra:e.target_extra,row}),e);
    incoming.add(key);newLinks++;nnew++;
   }else{
    C("prior_target_kind",e.target_kind==="prior",e);
    C("prior_target_complete_row",priorKeys.has(key)&&eq(priorKeys.get(key).row,row),key);
    linkedPrior.set(key,{phase:l.phase,old_index:e.target_old_index,extra:e.target_extra,row});priorLinks++;nprior++;
   }
   C("natural_retained_depth",row.length===n.row.length-((l.phase-1)%4===0?1:0),e);
  }
  perPhase.push({phase:l.phase,new_links:nnew,prior_links:nprior,complete_edge_list_pin:H.pin(JSON.stringify(l.edges))});
 }
 for(const r of data.rejected){
  const src=levels.get(r.phase);
  C("rejected_source_index",src&&Number.isInteger(r.source)&&0<=r.source&&r.source<src.nodes.length,r);
  C("rejected_eta_bit",r.eta===0||r.eta===1,r);C("rejected_old_carry_bit",r.old_carry===0||r.old_carry===1,r);
  const slot=r.phase+"/"+r.source+"/"+r.eta,n=src.nodes[r.source];
  C("rejected_unique_slot",!slots.has(slot),r);slots.set(slot,"rejected");
  C("exact_saved_edge_absence",!oldSlots.get(r.phase+1).has(2*n.old_index+r.old_carry),r);
 }
 for(const l of data.levels.filter(l=>l.phase<45))for(let i=0;i<l.nodes.length;i++)for(const e of[0,1])C("both_source_carry_slots",slots.has(l.phase+"/"+i+"/"+e));
 for(const l of data.levels.filter(l=>l.phase>22))for(const n of l.nodes)C("every_noninitial_node_reached",incoming.has(l.phase+"/"+n.old_index+"/"+n.extra));
 const listed=new Map(data.prior_targets.map(n=>[n.phase+"/"+n.old_index+"/"+n.extra,n]));
 C("prior_descriptors_unique",listed.size===data.prior_targets.length);
 C("prior_descriptors_complete",eq([...listed.keys()].sort(),[...linkedPrior.keys()].sort()));
 for(const [k,n]of linkedPrior)C("prior_descriptor_exact",eq(listed.get(k),n),k);
 C("new_links24122",newLinks===24122&&newLinks===data.counts.new_links);
 C("prior_links640",priorLinks===640&&priorLinks===data.counts.links_to_prior);
 C("prior_targets290",linkedPrior.size===290&&data.counts.distinct_prior_targets===290);
 C("rejected6934",data.rejected.length===6934&&data.counts.absent_saved_edges===6934);
 C("slots31696",slots.size===31696&&data.counts.carry_values_reconstructed===31696);
 return{schema:"P196.negative123.edge-lineage-review.v1",status:"PASS_STATIC_SAVED_REFERENCE_ONLY",checks:ck,total_checks:Object.values(ck).reduce((a,b)=>a+b,0),counts:{new_links:newLinks,prior_links:priorLinks,prior_targets:linkedPrior.size,rejected_slots:data.rejected.length,all_carry_slots:slots.size},per_phase:perPhase,complete_prior_targets:data.prior_targets,transition_arithmetic:false,stored_old_carry_note:"Each stored old_carry is matched to its original saved edge. The source formula was independently read; no coefficient transition was reevaluated.",subject_invocations:0};
}