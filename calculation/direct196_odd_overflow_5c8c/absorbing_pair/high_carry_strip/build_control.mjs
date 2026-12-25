export function buildNontrappedControl(existing,masked,deltas,lookahead,cases,cached,targetIndex,nextEdgeIndex) {
 const known=new Map(cached), c=cases.find(x=>x.m===6&&x.b===0);
 const target=c.records[targetIndex];
 if(!target||target.depth!==23||target.mask!==7)throw Error("target scope");
 const chain=[];let cur=targetIndex;
 while(c.records[cur].parent!==null){chain.push(c.records[cur]);cur=c.records[cur].parent;}
 chain.reverse();const seed19=c.records[cur], rows19=lookahead.frontier.find(x=>x.state===seed19.state);
 const w19=rows19?.witnesses.find(w=>w.mask===seed19.mask);
 if(!w19)throw Error("missing depth19 provenance");
 const before19=lookahead.stages[1].frontier[w19.from_index];
 const w18=before19.witnesses.find(w=>w.mask===w19.from_mask);
 const data=[...existing.stages,...deltas.filter(x=>x.width<=18)];
 const masks=[...masked.masked_stages,...lookahead.extension_masks];
 let index=w18.source_index,mask=w19.from_mask;
 const reverse=[];
 for(let width=18;width>=1;width--){
   const stage=data.find(x=>x.width===width),ms=masks.find(x=>x.width===width);
   const w=ms.witness_predecessors.find(x=>x[0]===index&&x[1]===mask);
   if(!w)throw Error("missing original predecessor "+width);
   const edge=stage.edges[w[4]],from=JSON.parse(edge.from),to=JSON.parse(edge.to);
   if(JSON.stringify(to)!==JSON.stringify(stage.states[index]))throw Error("target provenance");
   reverse.push({column:width-1,source:from.states,target:to.states,route_source:from.route,
     route_target:to.route,coefficients:edge.coefficients,
     provenance:{kind:"retained_original_stage",width,edge_index:w[4],target_index:index,target_mask:mask,source_index:w[2],source_mask:w[3]}});
   index=w[2];mask=w[3];
 }
 if(mask!==0)throw Error("initial mask");
 const path=reverse.reverse();
 const source18=JSON.stringify(path.at(-1).target);
 if(source18!==before19.state)throw Error("depth18 splice");
 const e19=known.get(source18)?.[w19.edge_index];
 if(!e19||e19.to!==seed19.state)throw Error("depth19 edge");
 path.push({column:18,source:JSON.parse(source18),target:JSON.parse(e19.to),
   route_source:path.at(-1).route_target,route_target:path.at(-1).route_target,
   coefficients:e19.coefficients,provenance:{kind:"saved_complete_outgoing",source_state:source18,cached_edge_index:w19.edge_index}});
 for(const r of chain){
   const from=JSON.stringify(path.at(-1).target),edge=known.get(from)?.[r.edge.cached_edge_index];
   if(!edge||edge.to!==r.state||JSON.stringify(edge.coefficients)!==JSON.stringify(r.edge.coefficients))throw Error("continuation edge");
   path.push({column:path.length,source:JSON.parse(from),target:JSON.parse(r.state),
     route_source:path.at(-1).route_target,route_target:path.at(-1).route_target,
     coefficients:edge.coefficients,provenance:{kind:"saved_complete_outgoing",source_state:from,cached_edge_index:r.edge.cached_edge_index}});
 }
 const last=known.get(target.state)?.[nextEdgeIndex];
 if(!last)throw Error("missing chosen final edge");
 path.push({column:23,source:JSON.parse(target.state),target:JSON.parse(last.to),
   route_source:path.at(-1).route_target,route_target:path.at(-1).route_target,
   coefficients:last.coefficients,provenance:{kind:"saved_complete_outgoing",source_state:target.state,cached_edge_index:nextEdgeIndex}});
 return {schema:"p196.saved_nontrapped_prefix_control.v1",status:"EXACT_RETAINED_PATH_NOT_PHYSICAL_CENTRE",
   m:6,b:0,depth:24,path,fixed_prefixes:existing.fixed,growth:[1,1,0,0,0,0,1,0,1,0],
   initial_mask:0,final_mask:7,terminal_known_outgoing:known.has(last.to),
   target_record_index:targetIndex,guarded_seed_index:target.seed_index,
   scope:"One coherent original ten-row prefix with K/I/G high witnesses, avoiding both trap polarities. No centre, complete finite word, ordinary realization, actual196 occurrence, or extra S-to-R history is asserted."};
}
