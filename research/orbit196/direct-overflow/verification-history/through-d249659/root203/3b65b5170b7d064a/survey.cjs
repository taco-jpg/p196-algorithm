return function survey(keys){
 const set=new Set(keys),word=w=>w.reduce((a,x)=>19*a+x,1),allowed=w=>set.has(word(w.slice(0,3)));
 function ng(ys){
  let rows=[{q:[],l:0,h:0}];
  for(const y of ys){const next=[];for(const r of rows)for(let x=0;x<19;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)
   if(a===Math.floor((x+r.l)/10)&&r.h===Math.floor((x+b)/10)&&y+10*(a+r.h)===2*x+r.l+b)next.push({q:[...r.q,x],l:a,h:b});
   rows=next;
  }
  return rows.map(r=>({mode:"N",q:r.q,low:r.l,far:r.h}));
 }
 function grow(ys){
  const v=ys[0];if(v<1||v>10)return[];
  const q0=v===10?9:v+9;let states=[{q:[q0],l:Math.floor(q0/10),h:1}];
  for(const y of ys.slice(1)){let next=[];for(const s of states)for(let x=0;x<19;x++)for(let z=0;z<2;z++)
    if(s.h===Math.floor((s.q.at(-1)+z)/10)&&y===(x+s.l)%10+(s.q.at(-1)+z)%10)
     next.push({q:[...s.q,x],l:Math.floor((x+s.l)/10),h:z});
    states=next;
  }
  return states.flatMap(s=>[0,1].filter(z=>s.h===Math.floor((s.q.at(-1)+z)/10)).map(z=>({mode:"G",q:s.q,low:s.l,far:z})));
 }
 const starts=[[12,6,15,4,5,6],[12,6,15,4,5,15],[12,6,15,4,14,6],[12,6,15,4,14,15],[12,6,15,13,5,6],[12,6,15,13,5,15],[12,6,15,13,14,6],[12,6,15,13,14,15]],first=starts.map(w=>({word:w,all:[...ng(w),...grow(w)],allowed:[...ng(w),...grow(w)].filter(r=>allowed(r.q))}));
 let seen=new Set(),front=starts,nodes=[];const levels=[];
 for(let depth=0;depth<16&&front.length;depth++){
  const next=[];let blocked=0,repeat=0,all=0;
  for(const w of front){const key=w.join(",");if(seen.has(key)){repeat++;continue;}seen.add(key);
   const edges=[...ng(w),...grow(w)],safe=edges.filter(r=>allowed(r.q));
   all+=edges.length;blocked+=edges.length-safe.length;
   nodes.push({word:w,edges:safe.map(r=>({mode:r.mode,word:r.q})),absent:edges.filter(r=>!allowed(r.q)).map(r=>({mode:r.mode,head:r.q.slice(0,3)}))});
   for(const r of safe)next.push(r.q);
  }
  levels.push({depth,front:front.length,all,absent:blocked,repeat,unique:seen.size});
  front=[...new Map(next.map(w=>[w.join(","),w])).values()];
  if(seen.size>3000)break;
 }
 return{schema:"p196-third-one-local-ancestry-survey-v1",first,levels,nodes,keys_used:keys.length,
 qualification:"Exploratory local relaxed predecessor graph only, filtered by an existing late-time prefix invariant. No actual reachability, clock bound, sufficient physical width, or global exclusion is asserted. Original invariant and orbit were not recomputed."};
};