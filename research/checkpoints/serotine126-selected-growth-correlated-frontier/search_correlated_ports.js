function inversePorts(y,g){
 let states=[{q:[],lo:[0],hi:[g]}];
 for(let i=0;i<y.length;i++){
  const next=[];
  for(const s of states)for(let x=i===0?1:0;x<=18;x++)for(let b=0;b<=1;b++){
   const lo=s.lo[i],hi=s.hi[i],a=Math.floor((x+lo)/10);
   if(Math.floor((x+b)/10)!==hi)continue;
   const out=g===0?(x+lo)%10+(x+b)%10:i===0?x+1-10*a:(x+lo)%10+(s.q[i-1]+hi)%10;
   if(out!==y[i])continue;
   next.push({q:[...s.q,x],lo:[...s.lo,a],hi:[...s.hi,b]});
  }
  states=next;
 }
 return states.map(s=>({g,...s}));
}


function correlatedSearch(inverse,cap,prior){
 const outerOneAllowed=q=>q[0]!==1||(q[1]<=10&&q[2]<=18&&(q[1]!==0||q[2]>=9)&&(q[1]===0||(q[1]<=q[2]+2&&q[2]<=q[1]+9)));
 const key=s=>[s.g,...s.q,...s.lo,...s.hi].join(",");
 const roots=[0,1].map(f=>({g:1,q:[14,10,4,5],lo:[0,1,1,0,0],hi:[1,1,0,0,f]}));
 const state=prior||{schema:"p196-correlated-selected-prefix-search-v1",cap,roots:roots.map(key),nodes:roots.map(s=>({key:key(s),state:s,depth:0,processed:false})),queue:roots.map(key),edges:[],pruned:[],width4_barriers:[],expanded:0,status:"RUNNING"}; state.cap=cap;
 const map=new Map(state.nodes.map(x=>[x.key,x]));
 while(state.queue.length&&state.expanded<cap){
  const k=state.queue.shift(),node=map.get(k),s=node.state;
  const w4=s.q[0]===s.q[3]&&s.q[1]===s.q[2]&&s.g===s.lo[4]&&s.hi.every((x,i)=>x===s.lo[4-i]);
  node.processed=true;state.expanded++;
  if(w4){state.width4_barriers.push({key:k,state:s,depth:node.depth});node.terminal="POTENTIAL_WIDTH4_BOUNDARY";continue;}
  const ins=[...inverse(s.q,0),...inverse(s.q,1)];
  for(const t of ins){
   const tk=key(t);
   if(!outerOneAllowed(t.q)){state.pruned.push({from:k,to:tk,rule:"ACCEPTED_ACTUAL196_OUTER_ONE_TAIL",state:t});continue;}
   const witnesses=[];
   if(t.g===1)for(let i=0;i<4;i++)if(t.q[i]===9&&t.lo[i+1]===0&&t.hi[i+1]===1&&s.hi[i+1]!==0)witnesses.push(i);
   if(witnesses.length){state.pruned.push({from:k,to:tk,rule:"ACCEPTED_GROWING_NINE_UPPER_CUT",indices:witnesses,state:t});continue;}
   state.edges.push({from:k,to:tk});
   if(!map.has(tk)){const n={key:tk,state:t,depth:node.depth+1,processed:false};state.nodes.push(n);map.set(tk,n);state.queue.push(tk);}
  }
  node.port_count=ins.length;
 }
 state.status=state.queue.length?"CAP_REACHED_NOT_CLOSED":state.width4_barriers.length?"LOCAL_CLOSURE_WITH_UNRESOLVED_WIDTH4_BOUNDARIES":"COMPLETE_LOCAL_CLOSURE_NO_WIDTH4_BOUNDARY";
 state.scope="Necessary local inverse ports only, with accepted actual196 outer-one pruning and accepted growing-nine cross-row upper-cut pruning. This execution is not a Lean certificate, occurrence, or exclusion.";
 return state;
}

// Execute at cap128, then resume that exact state at cap512.
