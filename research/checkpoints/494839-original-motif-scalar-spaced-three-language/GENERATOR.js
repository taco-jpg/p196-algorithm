function back3(s,z) {
 const ll=Math.floor(s/10/8),hh=Math.floor(s/10)%8,d=s%10,old=z%10,out=[];
 function scan(t,ao,bo,l,h) {
  if(t<0){out.push([10*ao+bo,(l*8+h)*10+old]);return;}
  const raw=t===2?d:bo,total=ao+10*((ll>>t)&1);
  for(let j=0;j<=1;j++){if(j>total)continue;const q=total-j,high=q+((hh>>t)&1);
   if(q>18||high%10!==raw)continue;
   for(let a=0;a<10;a++)if(a<=q&&q-a<10)scan(t-1,a,q-a,l+j*(2**t),h+Math.floor(high/10)*(2**t));
  }
 }
 scan(2,Math.floor(z/10),z%10,0,0);return out;
}
function scc(nodes,edges) {
 const adj=Array.from({length:nodes},()=>[]),rev=Array.from({length:nodes},()=>[]);
 for(const e of edges){adj[e.from].push(e.to);rev[e.to].push(e.from);}
 const seen=new Uint8Array(nodes),order=[];
 for(let a=0;a<nodes;a++)if(!seen[a]){seen[a]=1;const st=[[a,0]];while(st.length){const f=st[st.length-1];if(f[1]<adj[f[0]].length){const b=adj[f[0]][f[1]++];if(!seen[b]){seen[b]=1;st.push([b,0]);}}else{order.push(f[0]);st.pop();}}}
 const ids=new Int32Array(nodes);ids.fill(-1);let n=0;
 for(let i=order.length-1;i>=0;i--){const a=order[i];if(ids[a]>=0)continue;ids[a]=n;const st=[a];while(st.length){const x=st.pop();for(const y of rev[x])if(ids[y]<0){ids[y]=n;st.push(y);}}n++;}
 return {ids,count:n};
}
function closeThreeLanguage(roundLimit=12,edgeLimit=1500000) {
 let A=new Set([186,640+453]),P=new Set(["186,1093","1093,186"]);const cache=new Map(),rounds=[];
 for(let round=0;round<roundLimit;round++){
  const letters=[...A].sort((a,b)=>a-b),index=new Map(letters.map((x,i)=>[x,i])),next=new Map(letters.map(x=>[x,[]]));
  for(const k of P){const [a,b]=k.split(",").map(Number);next.get(a).push(b);}
  const edges=[];let cut=false;
  outer:for(const a of letters){const phase=Math.floor(a/640),p=a%640,ai=index.get(a);
   for(let z=0;z<100;z++){const key=p*100+z;if(!cache.has(key))cache.set(key,back3(p,z));
    for(const [b,o]of cache.get(key)){if(b>=100||o>=640)throw Error("encoding out of range");
     for(const c of next.get(a)){if(Math.floor(c/640)===phase)throw Error("phase adjacency");
      edges.push({from:ai*100+z,to:index.get(c)*100+b,out:phase*640+o,port:a,seam:z,prior:c,prior_seam:b});
      if(edges.length>edgeLimit){cut=true;break outer;}
     }
    }
   }
  }
  if(cut)return {status:"INCOMPLETE_EDGE_BOUND",rounds,letters,pairs:[...P],round,edge_limit:edgeLimit,partial_edges:edges.length};
  const C=scc(letters.length*100,edges),cyc=edges.filter(e=>C.ids[e.from]===C.ids[e.to]);
  const outgoing=new Map();for(const e of cyc){if(!outgoing.has(e.from))outgoing.set(e.from,[]);outgoing.get(e.from).push(e);}
  const outA=new Set(),outP=new Set();for(const e of cyc){outA.add(e.out);for(const f of outgoing.get(e.to)||[])outP.add(e.out+","+f.out);}
  const addedA=[...outA].filter(x=>!A.has(x)),addedP=[...outP].filter(x=>!P.has(x));
  const row={round,letters:letters.length,pairs:P.size,vertices:letters.length*100,edges:edges.length,components:C.count,cyclic_edges:cyc.length,new_letters:addedA,new_pairs:addedP.length,outer_in_output:outA.has(41)||outA.has(681)};
  rounds.push(row);
  if(row.outer_in_output){const bad=cyc.find(e=>e.out%640===41);return {status:"OUTER_PORT_IN_CYCLIC_OUTPUT_LANGUAGE",rounds,letters,pairs:[...P],witness_edge:bad,edges,component_ids:[...C.ids]};}
  if(!addedA.length&&!addedP.length)return {status:"EXACT_FINITE_PHASE_TAGGED_LANGUAGE_FIXED_POINT",rounds,letters,pairs:[...P],edges,component_ids:[...C.ids]};
  for(const x of addedA)A.add(x);for(const x of addedP)P.add(x);
 }
 return {status:"INCOMPLETE_ROUND_BOUND",rounds,letters:[...A],pairs:[...P],round_limit:roundLimit};
}
