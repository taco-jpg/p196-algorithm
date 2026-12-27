const H=new Function(input.hashSource)(),checks=[];
function ck(name,ok){checks.push({name,pass:!!ok});if(!ok)throw Error(name);}
for(const[k,p]of Object.entries(input.pins))ck("complete input "+k,H.textPin(input.bodies[k]).git_blob===p.git_blob);
const old=JSON.parse(input.bodies.upstream),coupling=JSON.parse(input.bodies.coupling);
const names=["X","W","V","S","M"],clocks=[1,0,0,0,1],states=[],ids=new Map(),seedIds=[],seedTraces=[];
const pack=p=>p.flatMap(x=>[x.q,x.ln,x.bn]),unpack=v=>names.map((_,i)=>({q:v[3*i],ln:v[3*i+1],bn:v[3*i+2]})),key=v=>v.join(",");
const candidates=coupling.canonical_rows.filter(r=>r.KJCBF7[0]===9);
for(const r of candidates)for(const oldIndex of r.upstream_rows){
 const z=old.column7.rows[oldIndex];ck("retained seed M row "+oldIndex,z.M7===r.M7&&z.six.M6===r.M6);
 const p=["X","W","V","S"].map(n=>({q:z[n+"7"],ln:z.low8[n],bn:z.back8[n]}));p.push({q:r.M7,ln:r.Mlow8,bn:r.Mback8});
 const prior=["X","W","V","S"].map(n=>({q:z.six[n+"6"],ln:z.six.low7[n],bn:z.six.back7[n]}));prior.push({q:r.M6,ln:r.Mlow7,bn:r.Mback7});ck("complete retained five-row seed join "+oldIndex,validatesValues(prior,p));
 const v=pack(p),k=key(v);if(!ids.has(k)){const id=states.length;ids.set(k,id);states.push(v);seedIds.push(id);seedTraces.push({state:id,old_row:oldIndex,M6:r.M6,M7:r.M7,Mback7:r.Mback7,K7:r.KJCBF7[0]});}
}
function successors(prev){
 let paths=[];
 for(let q=0;q<=18;q++)for(let bn=0;bn<=1;bn++){if(Math.floor((q+bn)/10)!==prev[0].bn)continue;const low=prev[0].ln;paths.push([{q,low,back:prev[0].bn,ln:Math.floor((q+low)/10),bn}]);}
 for(let r=0;r<4;r++){const next=[];for(const p of paths){const z=p[r],q=clocks[r]===0?(z.q+z.low)%10+(z.q+z.bn)%10:(z.q+z.low)%10+(prev[r].q+z.back)%10;
  for(let bn=0;bn<=1;bn++){if(q>18||Math.floor((q+bn)/10)!==prev[r+1].bn)continue;const low=prev[r+1].ln;next.push([...p,{q,low,back:prev[r+1].bn,ln:Math.floor((q+low)/10),bn}]);}
 }paths=next;}
 return paths.filter(p=>{const m=p[4];return (m.q+m.low)%10+(prev[4].q+m.back)%10===9;});
}
const edges=[],parents={},depth=states.map(()=>0),expanded=[],blocked=[];let complete=true;
for(let at=0;at<states.length;at++){
 if(at>=input.limits.expanded){complete=false;break;}let omitted=0,generated=0;
 for(const p of successors(unpack(states[at]))){generated++;if(edges.length>=input.limits.edges){omitted++;complete=false;continue;}const v=pack(p),k=key(v);let to=ids.get(k);if(to===undefined){if(states.length>=input.limits.states){omitted++;complete=false;continue;}to=states.length;ids.set(k,to);states.push(v);depth.push(depth[at]+1);parents[to]={from:at,edge:edges.length};}
 edges.push([at,to]);}
 expanded.push({state:at,generated,omitted});if(omitted)blocked.push(at);
}
function validates(u,v){const p=unpack(states[u]),q=unpack(states[v]);for(let r=0;r<5;r++){const a=q[r];if(a.q<0||a.q>18||Math.floor((a.q+p[r].ln)/10)!==a.ln||Math.floor((a.q+a.bn)/10)!==p[r].bn)return false;const emitted=clocks[r]===0?(a.q+p[r].ln)%10+(a.q+a.bn)%10:(a.q+p[r].ln)%10+(p[r].q+p[r].bn)%10;if(emitted!==(r===4?9:q[r+1].q))return false;}return true;}
ck("every new edge satisfies all five actual rows and K output9",edges.every(([u,v])=>validates(u,v)));
function validatesValues(p,q){for(let r=0;r<5;r++){const a=q[r];if(a.q<0||a.q>18||![0,1].includes(a.ln)||![0,1].includes(a.bn)||Math.floor((a.q+p[r].ln)/10)!==a.ln||Math.floor((a.q+a.bn)/10)!==p[r].bn)return false;const emitted=clocks[r]===0?(a.q+p[r].ln)%10+(a.q+a.bn)%10:(a.q+p[r].ln)%10+(p[r].q+p[r].bn)%10;if(emitted!==(r===4?9:q[r+1].q))return false;}return true;}
const adj=states.map(()=>[]),indeg=states.map(()=>0);edges.forEach(([u,v],i)=>{adj[u].push({v,i});indeg[v]++;});
const color=states.map(()=>0);let cycle=null;
for(let root=0;root<states.length&&!cycle;root++){if(color[root])continue;color[root]=1;const stack=[{u:root,next:0,via:null}];
 while(stack.length&&!cycle){const top=stack.at(-1);if(top.next>=adj[top.u].length){color[top.u]=2;stack.pop();continue;}
 const e=adj[top.u][top.next++];if(color[e.v]===0){color[e.v]=1;stack.push({u:e.v,next:0,via:e.i});}
 else if(color[e.v]===1){const pos=stack.findIndex(x=>x.u===e.v),cycleEdges=stack.slice(pos+1).map(x=>x.via).concat(e.i);let u=e.v;const prefix=[];while(parents[u]){prefix.push(parents[u].edge);u=parents[u].from;}prefix.reverse();cycle={entry:e.v,seed:u,prefix_edges:prefix,cycle_edges:cycleEdges,states:cycleEdges.map(i=>states[edges[i][0]])};}
 }}
const queue=[];indeg.forEach((d,i)=>{if(!d)queue.push(i);});const longest=states.map(()=>-Infinity);seedIds.forEach(i=>longest[i]=0);
for(let i=0;i<queue.length;i++){const u=queue[i];for(const e of adj[u]){longest[e.v]=Math.max(longest[e.v],longest[u]+1);if(--indeg[e.v]===0)queue.push(e.v);}}
const acyclic=queue.length===states.length,maxAdditional=complete&&acyclic?Math.max(...longest):null;
if(cycle)ck("complete local cycle closes with verified edges",edges[cycle.cycle_edges.at(-1)][1]===cycle.entry&&cycle.cycle_edges.every(i=>validates(...edges[i])));
const expectedFamilies=["3,5,11,2,6,2","3,6,13,7,15,3","12,8,16,12,6,4","12,9,18,17,15,5"].sort(),families=new Set();
for(const r of candidates)for(const id of r.upstream_rows){const z=old.column7.rows[id];families.add([r.M6,z.W7,z.V7,z.S7,r.M7,z.X7-9*z.six.back7.X].join(","));ck("seed X matched actual carry "+id,z.low8.X===z.six.back7.X);}
ck("exact four retained seed families",JSON.stringify([...families].sort())===JSON.stringify(expectedFamilies));
return {schema:"p196-group3-upper-five-row-nine-continuation-v1",status:complete?"COMPLETE_LOCAL_DATA":"BOUNDED_PARTIAL_LOCAL_DATA",checks,names,clocks,limits:input.limits,seed_column:7,seed_count:seedIds.length,seeds:seedIds,seedTraces,seed_families:[...families].sort(),state_encoding:"Five triples [coefficient,next low carry,next reflected carry] for X/W/V/S/M; both growing predecessors retained.",states,edges,parents,expanded,blocked_frontier:blocked,complete,acyclic,positive_cycle:cycle,max_additional_nine_columns:maxAdditional,conditional_first_exit_upper_bound:complete&&acyclic?8+maxAdditional:null,qualification:["Old40/688 upstream and column7 coupling records are reused, not regenerated.","Only X/W/V/S/M local equations and growing output K=9 are included; K/J/C/B/F/A/E/D global constraints are not asserted.","A local closed cycle is not an actual196 orbit, finite symmetric word, or P196 return cycle.","A uniform bound, if reported from a complete acyclic graph, remains a DATA conjecture pending analytic Lean formalization.","No native Lean, host executor, provider-original intake or ref mutation."]};
