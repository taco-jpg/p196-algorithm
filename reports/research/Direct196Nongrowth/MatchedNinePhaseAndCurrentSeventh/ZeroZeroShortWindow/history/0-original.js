"use strict";
const H=new Function(input.hash_helper+";return{utf8,sha256,gitBlob};")();
const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
const checks=[];function ck(n,p,d=null){checks.push({name:n,pass:!!p,detail:d});if(!p)throw Error(n);}
for(const[k,s]of Object.entries(input.bodies))ck("complete input "+k,JSON.stringify(pin(s))===JSON.stringify(input.pins[k]));
const prior=JSON.parse(input.bodies.original_prefix_data),oldZero=JSON.parse(input.bodies.original_zero_data);
const names=["X","W","V","S","M","K","J","C","B","F","A","E","D"],clock=[1,0,0,0,1,0,0,0,0,1,1,1,0];
function six(rec){
 let paths=[];
 for(let q=0;q<19;q++)for(let b=0;b<2;b++){
  const back=Math.floor((q+b)/10);if(!rec.back6_allowed[0].includes(back))continue;
  paths.push([{q,low:rec.low6[0],back,ln:Math.floor((q+rec.low6[0])/10),bn:b}]);
 }
 for(let r=0;r<12;r++){const out=[];for(const p of paths){
  const z=p[r],q=clock[r]===0?(z.q+z.low)%10+(z.q+z.bn)%10:(z.q+z.low)%10+(rec.prefixes[r][5]+z.back)%10;
  for(let b=0;b<2;b++){const back=Math.floor((q+b)/10);if(q>18||!rec.back6_allowed[r+1].includes(back))continue;out.push([...p,{q,low:rec.low6[r+1],back,ln:Math.floor((q+rec.low6[r+1])/10),bn:b}]);}
 }paths=out;}return paths;
}
function successors(prev){
 let paths=[];
 for(let q=0;q<19;q++)for(let b=0;b<2;b++){
  if(Math.floor((q+b)/10)!==prev[0].bn)continue;
  paths.push([{q,low:prev[0].ln,back:prev[0].bn,ln:Math.floor((q+prev[0].ln)/10),bn:b}]);
 }
 for(let r=0;r<12;r++){const out=[];for(const p of paths){
  const z=p[r],q=clock[r]===0?(z.q+z.low)%10+(z.q+z.bn)%10:(z.q+z.low)%10+(prev[r].q+z.back)%10;
  for(let b=0;b<2;b++){if(Math.floor((q+b)/10)!==prev[r+1].bn)continue;out.push([...p,{q,low:prev[r+1].ln,back:prev[r+1].bn,ln:Math.floor((q+prev[r+1].ln)/10),bn:b}]);}
 }paths=out;}return paths;
}
const completeKey=p=>p.map(z=>[z.q,z.low,z.back,z.ln,z.bn].join(",")).join(";");
const pack=p=>p.flatMap(z=>[z.q,z.ln,z.bn]),unpack=v=>Array.from({length:13},(_,i)=>({q:v[3*i],ln:v[3*i+1],bn:v[3*i+2]}));
const stateKey=v=>v.join(",");
const selected=new Map();for(const r of prior.complete_prefix_records){if(r.group!==0||r.delta!==0)continue;const k=r.group+":"+r.delta+":"+r.low6[0];if(!selected.has(k))selected.set(k,r);}
const states=[],ids=new Map(),seedTraces=[],seeds=[],seedChecks=[];
function initialAdd(p,trace){const v=pack(p),k=stateKey(v);if(ids.has(k))return ids.get(k);const id=states.length;ids.set(k,id);states.push(v);seeds.push(id);seedTraces.push({state:id,...trace});return id;}
for(const[k,rec]of selected){
 const p6s=six(rec).filter(p=>p[4].q===0),p7s=new Map();let sevenEdges=0,eightEdges=0;
 for(const p6 of p6s)for(const p7 of successors(p6)){if(p7[4].q!==0)continue;sevenEdges++;const h=completeKey(p7);if(!p7s.has(h))p7s.set(h,{p6,p7});}
 for(const{p6,p7}of p7s.values())for(const p8 of successors(p7)){
  eightEdges++;if(p8[8].q!==9||p8[9].q!==0)throw Error("old zero block mismatch");
  initialAdd(p8,{key:k,column6:p6,column7:p7,column8:p8});
 }
 const expected=oldZero.reports.find(x=>x.key===k);
 ck("exact retained complete seed counts "+k,p6s.length===expected.six&&sevenEdges===expected.seven_edges&&p7s.size===expected.seven_unique&&eightEdges===expected.eight_edges,{six:p6s.length,seven_edges:sevenEdges,seven_unique:p7s.size,eight_edges:eightEdges});
 seedChecks.push({key:k,six:p6s.length,sevenEdges,sevenUnique:p7s.size,eightEdges});
}
const edges=[],parents={},depth=states.map(()=>0),expanded=[],blocked=[];let capReached=false;
for(let at=0;at<states.length;at++){
 if(at>=input.limits.expanded_states){capReached=true;break;}
 const prev=unpack(states[at]);let generated=0,kept=0,omitted=0;
 for(const p of successors(prev)){
  generated++;
  if(p[8].q!==9)continue;
  if(p[9].q!==0)throw Error("B-nine actual carries failed F-zero");
  const v=pack(p),k=stateKey(v);let to=ids.get(k);
  if(to===undefined){
   if(states.length>=input.limits.states){capReached=true;omitted++;continue;}
   to=states.length;ids.set(k,to);states.push(v);depth.push(depth[at]+1);parents[to]={from:at,edge:edges.length};
  }
  if(edges.length>=input.limits.edges){capReached=true;omitted++;continue;}
  edges.push([at,to]);kept++;
 }
 expanded.push({state:at,generated,kept,omitted});
 if(omitted)blocked.push(at);
 if(edges.length>=input.limits.edges)break;
}
const adj=states.map(()=>[]),rev=states.map(()=>[]);
edges.forEach(([u,v],i)=>{adj[u].push({v,i});rev[v].push(u);});
const seen=new Set(),order=[];
for(let root=0;root<states.length;root++){if(seen.has(root))continue;seen.add(root);const st=[[root,0]];while(st.length){const t=st[st.length-1],u=t[0];if(t[1]<adj[u].length){const v=adj[u][t[1]++].v;if(!seen.has(v)){seen.add(v);st.push([v,0]);}}else{order.push(u);st.pop();}}}
const assigned=new Set(),components=[];
for(const root of order.reverse()){if(assigned.has(root))continue;const st=[root],c=[];assigned.add(root);while(st.length){const u=st.pop();c.push(u);for(const v of rev[u])if(!assigned.has(v)){assigned.add(v);st.push(v);}}components.push(c.sort((a,b)=>a-b));}
const cyclic=components.filter(c=>c.length>1||adj[c[0]].some(e=>e.v===c[0]));
let cycle=null;
for(const comp of cyclic){
 const allowed=new Set(comp),root=comp[0],queue=[{v:root,path:[]}],seen=new Set([root]);let found=null;
 for(let qi=0;qi<queue.length&&!found;qi++){const cur=queue[qi];for(const e of adj[cur.v]){if(!allowed.has(e.v))continue;if(e.v===root){found=[...cur.path,e.i];break;}if(!seen.has(e.v)){seen.add(e.v);queue.push({v:e.v,path:[...cur.path,e.i]});}}}
 if(found){const path=[];let u=root;while(parents[u]){path.push(parents[u].edge);u=parents[u].from;}path.reverse();cycle={entry:root,seed:u,prefix_edges:path,cycle_edges:found,columns:found.map(i=>unpack(states[edges[i][1]]).map(z=>z.q))};break;}
}
function validateEdge(e){
 const prev=unpack(states[e[0]]),next=unpack(states[e[1]]);
 for(let r=0;r<13;r++){
  const q=next[r].q,lo=prev[r].ln,back=prev[r].bn,ln=next[r].ln,bn=next[r].bn;
  if(q<0||q>18||Math.floor((q+lo)/10)!==ln||Math.floor((q+bn)/10)!==back)return false;
  if(r<12){const emitted=clock[r]===0?(q+lo)%10+(q+bn)%10:(q+lo)%10+(prev[r].q+back)%10;if(emitted!==next[r+1].q)return false;}
 }
 return next[8].q===9&&next[9].q===0;
}
ck("every retained edge satisfies all13 actual carry rows and12 maps",edges.every(validateEdge),{edges:edges.length});
ck("all seed traces preserve M6=M7=0",seedTraces.every(t=>t.column6[4].q===0&&t.column7[4].q===0&&[9,18].includes(t.column8[4].q)));
if(cycle)ck("positive cycle closes complete local state",edges[cycle.cycle_edges[cycle.cycle_edges.length-1]][1]===cycle.entry&&cycle.cycle_edges.every(i=>validateEdge(edges[i])));
return JSON.stringify({
 schema:"group0-zero-zero-full-local-nine-corridor-v1",status:capReached?"BOUNDED_PARTIAL_LOCAL_GRAPH":"COMPLETE_REACHABLE_LOCAL_GRAPH",
 checks,check_count:checks.length,names,clocks:clock,limits:input.limits,seed_regeneration:seedChecks,seeds,seedTraces,
 state_encoding:"13 consecutive triples [previous coefficient, next low carry, next reflected carry]; all13 rows retained",
 states,edges,parents,depth,expanded,blocked_frontier:blocked,complete:!capReached,component_sizes:components.map(c=>c.length),positive_cycle:cycle,
 qualifications:["All retained transitions satisfy the exact same13 row carry equations and12 horizontal row maps.","The graph retains every previous coefficient, including both growing X/M histories and the later F/A/E growth histories.","A positive cycle is a complete local-stencil compatibility witness, not a globally symmetric finite-width history or actual196 occurrence.","No selected-Q certificate is replaced, and no unconditional recurrence theorem is asserted.","If a stated state/edge/expansion cap is reached, absence of further cycles or paths is not an exclusion.","The saved old zero-zero seed calculation is reused with exact count checks; no native or provider-original work occurs."]
},null,2)+"\n";
