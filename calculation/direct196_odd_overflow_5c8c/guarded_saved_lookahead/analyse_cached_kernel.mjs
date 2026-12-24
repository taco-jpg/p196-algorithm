// Cached-only post-budget analysis. No original outgoing transitions are queried.
function completeClosedKernel(knownPairs){
 const known=new Map(knownPairs),allowed=new Set(known.keys()),rev=new Map(),removed=[],q=[];
 for(const[s,es]of known){for(const e of es){if(!rev.has(e.to))rev.set(e.to,new Set());rev.get(e.to).add(s);}if(es.some(e=>!known.has(e.to)))q.push(s);}
 for(let i=0;i<q.length;i++){const s=q[i];if(!allowed.delete(s))continue;removed.push(s);for(const p of rev.get(s)||[])if(allowed.has(p))q.push(p);}
 return{closed:[...allowed],excluded:removed};
}

function savedMaskedLassos(knownPairs,seeds){
 const known=new Map(knownPairs),keys=[...known.keys()],g=new Map(),rev=new Map();
 for(const[s,es]of known){const e=es.map((x,i)=>({...x,index:i})).filter(x=>known.has(x.to));g.set(s,e);for(const x of e){if(!rev.has(x.to))rev.set(x.to,[]);rev.get(x.to).push(s);}}
 const seen=new Set(),order=[];
 for(const s of keys){if(seen.has(s))continue;seen.add(s);const st=[[s,0]];while(st.length){const e=st.at(-1),es=g.get(e[0]);if(e[1]===es.length){order.push(e[0]);st.pop();continue;}const t=es[e[1]++].to;if(!seen.has(t)){seen.add(t);st.push([t,0]);}}}
 const component=new Map(),comps=[];
 for(let i=order.length-1;i>=0;i--){const s=order[i];if(component.has(s))continue;const ci=comps.length,vs=[],st=[s];component.set(s,ci);while(st.length){const u=st.pop();vs.push(u);for(const p of rev.get(u)||[])if(!component.has(p)){component.set(p,ci);st.push(p);}}comps.push(vs);}
 const cyclic=new Set(comps.map((vs,i)=>vs.length>1||g.get(vs[0]).some(e=>e.to===vs[0])?i:-1).filter(i=>i>=0));
 function cycle(s){const ci=component.get(s),q=[{state:s,parent:null,edge:null}],vi=new Set([s]);for(let h=0;h<q.length;h++){const u=q[h];for(const e of g.get(u.state)){if(component.get(e.to)!==ci)continue;if(e.to===s){const path=[{from:u.state,...e}];for(let j=h;q[j].parent!==null;j=q[j].parent)path.push({from:q[q[j].parent].state,...q[j].edge});return path.reverse();}if(!vi.has(e.to)){vi.add(e.to);q.push({state:e.to,parent:h,edge:e});}}}throw Error("No cycle");}
 const reports=[];
 for(const seed of seeds){const q=[],seen=new Set();function add(state,mask,parent,edge,seed_index){const k=state+"|"+mask;if(seen.has(k))return;seen.add(k);q.push({state,mask,parent,edge,seed_index});}
 seed.states.forEach((n,i)=>add(n.state,n.mask,null,null,i));let found=null;
 for(let h=0;h<q.length;h++){const s=q[h];if(s.mask===7&&cyclic.has(component.get(s.state))){found=h;break;}for(const e of g.get(s.state)||[]){const bits=(e.coefficients[3]>=10?1:0)|(e.coefficients[5]>=10?2:0)|(e.coefficients[7]>=10?4:0);add(e.to,s.mask|bits,h,e,s.seed_index);}}
 let witness=null;if(found!==null){const path=[];for(let h=found;q[h].parent!==null;h=q[h].parent)path.push({from:q[q[h].parent].state,...q[h].edge});path.reverse();witness={seed:seed.states[q[found].seed_index],seed_depth:seed.depth,path,cycle:cycle(q[found].state),cycle_state:q[found].state,mask:7};}
 reports.push({m:seed.m,b:seed.b,reachable_examined:q.length,witness});
 }
 return{status:"SAVED_ORIGINAL_EDGES_PREFIX_LASSO_NOT_PHYSICAL_COMPLETION",original_queries:0,source_count:known.size,cyclic_components:cyclic.size,cyclic_sizes:[...cyclic].map(i=>comps[i].length).sort((a,b)=>b-a),reports};
}

export { completeClosedKernel, savedMaskedLassos };
