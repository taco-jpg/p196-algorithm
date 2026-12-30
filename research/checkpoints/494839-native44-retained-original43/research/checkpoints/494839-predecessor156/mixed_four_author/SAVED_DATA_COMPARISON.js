function checkMixedSavedData(data,flat,layers){
 const checks=[],joins=[],seedChecks=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ck=(n,p,a=null)=>{checks.push([n,!!p,a]);if(!p)throw Error(n+" "+JSON.stringify(a));};
 const fm=new Map(flat.source_stages.map(l=>[l.phase,l])),om=new Map(data.one_levels.map(l=>[l.phase,l])),tm=new Map(data.two_levels.map(l=>[l.phase,l])),prior=new Map(Array.from({length:32},(_,i)=>[22+i,new Set()]));
 for(const d of layers)for(const l of d.levels)for(const n of l.nodes)prior.get(l.phase).add(JSON.stringify(n.row));ck("prior26048",[...prior.values()].reduce((a,s)=>a+s.size,0)===26048);
 let on=0,tn=0,oe=0,te=0,pl=0;
 for(const[k,levels]of[["one",data.one_levels],["two",data.two_levels]])for(const l of levels){
  const old=fm.get(l.phase),saved=new Set((fm.get(l.phase+1)?.edges||[]).map(x=>x.join(","))),slots=new Set();
  l.nodes.forEach((n,j)=>{ck("retained_prefix",eq(n.row,[...old.states[n.old_index],...(k==="one"?[n.extra]:[n.first_extra,n.second_extra])]),[k,l.phase,j]);ck("bound",n.row.every(x=>Number.isInteger(x)&&x>=0&&x<=18),[k,l.phase,j]);if(k==="one")ck("fresh_not_prior",!prior.get(l.phase).has(JSON.stringify(n.row)),[l.phase,j]);});
  for(const e of l.edges){const n=l.nodes[e.source];ck("source",!!n);ck("bits",[e.eta,e.old_carry,...(k==="two"?[e.inner_carry]:[])].every(x=>x===0||x===1));const id=e.source+","+e.eta;ck("unique_slot",!slots.has(id));slots.add(id);ck("next",e.phase===l.phase+1);let t;
   if(e.kind==="prior_one"){t={old_index:e.old_index,row:[...fm.get(e.phase).states[e.old_index],e.extra]};ck("prior_target",prior.get(e.phase).has(JSON.stringify(t.row)));pl++;}
   else if(e.kind==="new_one")t=om.get(e.phase).nodes[e.target];else if(e.kind==="new_two")t=tm.get(e.phase).nodes[e.target];else throw Error("unknown kind");
   ck("target",!!t);ck("saved_edge",saved.has([n.old_index,e.old_carry,t.old_index].join(",")));}
  if(k==="one"){on+=l.nodes.length;oe+=l.edges.length;}else{tn+=l.nodes.length;te+=l.edges.length;}joins.push({kind:k,phase:l.phase,nodes:l.nodes,edge_count:l.edges.length,unrepresented_carry_slots:l.nodes.length*2-l.edges.length});
 }
 const a=new Set([...prior.get(22),...om.get(22).nodes.map(n=>JSON.stringify(n.row))]),b=new Set(tm.get(22).nodes.map(n=>JSON.stringify(n.row)));
 data.seeds.forEach((s,i)=>{ck("seed361",s.initial.length===361,i);const pairs=new Set();for(const p of s.initial){ck("pair_coverage",a.has(JSON.stringify([...s.row,p.first_extra]))||b.has(JSON.stringify([...s.row,p.first_extra,p.second_extra])),[i,p.first_extra,p.second_extra]);pairs.add(p.first_extra+","+p.second_extra);}ck("361distinct",pairs.size===361,i);const scalarCases=[];[2,8,14].forEach((x,j)=>{const present=a.has(JSON.stringify([...s.row,x]));ck("scalar_cover",present||(i===0&&j===1),[i,j]);ck("tail_nonscalar",s.row[11]!==x,[i,j]);scalarCases.push({base:[0,80,160][j],scalar22:x,present,exceptional:i===0&&j===1});});seedChecks.push({index:i,parameter:s.parameter,row:s.row,scalarCases});});
 ck("totals",eq([on,tn,oe,te,pl],[12536,842,20224,1668,1100]));ck("empty53",om.get(53).nodes.length===0&&tm.get(53).nodes.length===0);
 return{status:"STATIC_SAVED_REFERENCE_PASS",checks,joins,seedChecks,counts:{one_nodes:on,two_nodes:tn,one_edges:oe,two_edges:te,prior_links:pl},qualification:"No transition recomputation. Saved missing slots are not premises in any Lean checker. All finite sources remain NOT_INVOKED."};
}