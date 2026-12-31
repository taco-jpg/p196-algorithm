function findCachedShortObstructions(nodes,all,lift,maxDepth){
 const seed=[[5,9,10,15,9,9,9],[2,14,14,17,9,9,9],[1,7,7,8,14,14,9]],key=w=>w.join(",");
 const walk=rows=>{let s=all,t=[s];for(let i=1;i<rows.length;i++){s=lift(rows[i],rows[i-1],s);t.push(s);}return t;};
 let layer=new Map([[key(seed[2]),{word:seed[2],states:walk(seed).at(-1),path:seed}]]),failed=[],layers=[];
 for(let depth=0;depth<maxDepth;depth++){const next=new Map();let edges=0,cut=0,missing=0;
  for(const c of layer.values()){const node=nodes[key(c.word)];if(!node){missing++;continue;}
   for(const w of node.edges){edges++;const states=lift(w,c.word,c.states),path=[...c.path,w];
    if(!states.length){cut++;let found=null;for(let start=path.length-2;start>=0;start--){const rows=path.slice(start),trace=walk(rows);if(!trace.at(-1).length){found={rows,trace,edges:rows.length-1,root_depth:depth+1,starts_before_root:start<2};break;}}failed.push(found??{missing_suffix:true,path});continue;}
    const k=key(w);if(!next.has(k))next.set(k,{word:w,states:[],path});const n=next.get(k),merged=new Map(n.states.map(s=>[s.x*2+s.h,s]));for(const s of states)merged.set(s.x*2+s.h,s);n.states=[...merged.values()];
   }
  }layers.push({depth,words:layer.size,edges,cut,missing});layer=next;
 }
 const unique=new Map();for(const f of failed){if(f.missing_suffix)continue;const k=JSON.stringify(f.rows);if(!unique.has(k))unique.set(k,{...f,occurrences:0});unique.get(k).occurrences++;}
 return{schema:"P196_CACHED_SHORT_PHYSICAL_OBSTRUCTION_SURVEY_V1",status:"COMPUTATIONAL_WITNESSES_NOT_LEAN_VERIFIED",initialRows:seed,layers,failed_edge_visits:failed.length,missing_suffix:failed.filter(x=>x.missing_suffix),unique_short_blocks:[...unique.values()].sort((a,b)=>a.edges-b.edges||b.occurrences-a.occurrences||a.root_depth-b.root_depth),inverse_evaluations:0,qualification:"Individual cached nonliftable path witnesses only. Representative merged histories may have an earlier obstruction; suffixes are checked from unrestricted initial states. No branch coverage or new inverse evaluation."};
}
