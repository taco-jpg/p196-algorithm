// R93 saved-only graph classification after exactly32 complete new target rows.
// This file performs no predecessor enumeration and expands no missing target.
const enc=p=>p.reduce((a,d)=>19*a+d,0);
const dec=id=>{const p=Array(5);for(let i=4;i>=0;i--){p[i]=id%19;id=Math.floor(id/19);}return p;};
const bits=a=>a.reduce((n,b,i)=>n+(b<<i),0);
export function classifyAssigned32(savedPacked,newRows,cyclePhases){
 const rows=new Map(savedPacked.map(r=>[r[0],r]));
 if(rows.size!==28325||newRows.length!==32)throw Error("Scope mismatch");
 for(const r of newRows){if(rows.has(r.target_code))throw Error("Old row repeated");
   rows.set(r.target_code,[r.target_code,0,r.minimum_admissible_width,r.ports.map(p=>[enc(p.source),p.carry,bits(p.low),bits(p.back)])]);}
 const adj=new Map(),rev=new Map(),remaining=new Map(),height=new Map(),rank=new Map(),queue=[];
 for(const[id,row]of rows){const ss=[...new Set(row[3].map(r=>r[0]))];adj.set(id,ss);remaining.set(id,ss.length);height.set(id,0);
   for(const s of ss){if(!rev.has(s))rev.set(s,[]);rev.get(s).push(id);}if(!ss.length)queue.push(id);}
 for(let i=0;i<queue.length;i++){const id=queue[i];if(rank.has(id))throw Error("Repeated closure");rank.set(id,height.get(id));
   for(const p of rev.get(id)||[]){remaining.set(p,remaining.get(p)-1);height.set(p,Math.max(height.get(p),rank.get(id)+1));if(remaining.get(p)===0)queue.push(p);}}
 function cone(root){
   const seen=new Set([root]),known=[],missing=[],parent=new Map(),work=[root];
   for(let i=0;i<work.length;i++){const x=work[i];if(!rows.has(x)){missing.push(x);continue;}known.push(x);
     for(const q of adj.get(x)){if(!seen.has(q)){seen.add(q);parent.set(q,x);work.push(q);}}}
   function path(to){const out=[to];while(out[0]!==root){const p=parent.get(out[0]);if(p===undefined)throw Error("Missing BFS parent");out.unshift(p);}return out;}
   return {root,known,missing,seen,parent,path};
 }
 const reports=newRows.map(n=>{const c=cone(n.target_code);return {target:n.target,code:n.target_code,closed:rank.has(n.target_code),rank:rank.get(n.target_code)??null,
   cached_descendants:c.known.sort((a,b)=>a-b),missing_descendants:c.missing.sort((a,b)=>a-b),
   frontier_paths:c.missing.map(id=>({frontier:dec(id),ids:c.path(id),words:c.path(id).map(dec)}))};});
 const allReach=new Set(reports.flatMap(r=>r.cached_descendants)),visited=new Set(),finish=[];
 for(const root of allReach){if(visited.has(root))continue;visited.add(root);const st=[[root,0]];
   while(st.length){const last=st[st.length-1],children=adj.get(last[0]);
     if(last[1]>=children.length){finish.push(last[0]);st.pop();continue;}
     const child=children[last[1]++];if(allReach.has(child)&&!visited.has(child)){visited.add(child);st.push([child,0]);}}}
 const assigned=new Set(),components=[];
 for(let i=finish.length-1;i>=0;i--){const root=finish[i];if(assigned.has(root))continue;const comp=[],st=[root];assigned.add(root);
   while(st.length){const x=st.pop();comp.push(x);for(const p of rev.get(x)||[])if(allReach.has(p)&&!assigned.has(p)){assigned.add(p);st.push(p);}}
   if(comp.length>1||adj.get(comp[0]).includes(comp[0]))components.push(comp.sort((a,b)=>a-b));}
 for(const r of reports){const s=new Set(r.cached_descendants);r.cyclic_component_indices=components.map((c,i)=>c.some(x=>s.has(x))?i:-1).filter(i=>i>=0);
   r.status=r.closed?"CLOSED_ACYCLIC":r.cyclic_component_indices.length?(r.missing_descendants.length?"CYCLIC_AND_FRONTIER":"CYCLIC"):"UNEXPANDED_FRONTIER";
   if(r.closed&&(r.missing_descendants.length||r.cyclic_component_indices.length))throw Error("Closed status conflict");}
 const closedUnion=[...new Set(reports.filter(r=>r.closed).flatMap(r=>r.cached_descendants))].sort((a,b)=>a-b);
 const frontiers=[...new Set(reports.flatMap(r=>r.missing_descendants))].sort((a,b)=>a-b);
 const cycleConeRoots=cyclePhases.map(enc),namedCone=new Set();for(const root of cycleConeRoots)for(const x of cone(root).seen)namedCone.add(x);
 return {schema:"r93-exact32-cycle-exit-saved-closure-analysis-v1",status:"COMPUTATIONAL_ONLY_LEAN_CERTIFICATE_PENDING",
  original_complete_rows:28325,new_complete_rows:32,merged_complete_rows:rows.size,new_inverse_queries:0,
  global_finite_closed_rows:rank.size,
  new_root_reports:reports,
  newly_closed_roots:reports.filter(r=>r.closed).map(r=>({word:r.target,rank:r.rank,descendants:r.cached_descendants.length})),
  closed_certificate_rows:closedUnion.map(id=>({id,word:dec(id),rank:rank.get(id),minimum_admissible_width:rows.get(id)[2],complete_packed_ports:rows.get(id)[3]})),
  reachable_cyclic_components:components.map(c=>({ids:c,words:c.map(dec),complete_rows:c.map(id=>rows.get(id))})),
  exact_remaining_frontier:frontiers.map(id=>({id,word:dec(id),new_roots:reports.filter(r=>r.missing_descendants.includes(id)).map(r=>r.target)})),
  named_cycle_updated_cone:{total:namedCone.size,cached:[...namedCone].filter(x=>rows.has(x)).length,missing:[...namedCone].filter(x=>!rows.has(x)).length},
  limits:["All32 new target rows retain every original carry port.","Every28325 saved target is reused without re-enumeration.","No additional missing five-prefix row is expanded.","Finite local-prefix ranks do not assert full-word realizability or actual196 exclusion."]};
}
