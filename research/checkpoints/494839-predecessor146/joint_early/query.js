function joinAllRetainedFourRowFilters(p16,earlier,fixed19,inv,recordRoots){
 const baseline=new Map(),joined=new Map(),records=[];let removedFutureRecords=0;
 for(let i=0;i<p16.records.length;i++){const r=p16.records[i],er=earlier.records[r.earlier_record],g=er.groups[r.earlier_group],fr=fixed19.records[er.fixed19_record],mid=inv.preimages[fr.preimage],root=recordRoots[r.earlier_record],choices=r.choices.flatMap((c,j)=>c.allowed_states.length?[j]:[]);if(!choices.length)continue;
  if(!baseline.has(root))baseline.set(root,{record:i,choice:choices[0]});
  const future=g.future_four.filter(wi=>mid.witnesses[wi].four_ok&&mid.witnesses[wi].future_four_ok);removedFutureRecords+=g.future_four.length-future.length;
  records.push({phase16_record:i,preimage:fr.preimage,original_future:g.future_four,retained_future:future,compatible_phase16_choices:choices});
  if(future.length&&!joined.has(root))joined.set(root,{record:i,choice:choices[0],future:future[0]});
 }
 if(baseline.size!==156)throw Error("exact156 baseline");const previous=p16.modes.clock16.surviving_parameters,live=previous.filter(p=>joined.has([p.V,p.K,p.x,p.y].join(","))),excluded=previous.filter(p=>!joined.has([p.V,p.K,p.x,p.y].join(",")));
 return{schema:"P196.full-retained-four-row-join.v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED",records,surviving_parameters:live,excluded_parameters:excluded,witnesses:[...joined.entries()].map(([parameter,witness])=>({parameter,witness})),counts:{baseline:156,surviving:live.length,triples:new Set(live.map(p=>[p.V,p.K,p.x].join(","))).size,joined_contexts:records.length,removed_future_records:removedFutureRecords},scope:"SAME earlier17/19 four-row choices, moving16 endpoint, initial21 four-row, and saved future four-row filters simultaneously",model_calls:0,old_selector_replays:0,Lean_invocations:0};
}