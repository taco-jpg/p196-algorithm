return function depthSearch(previous, keys, limit){
 const sub=(a,b)=>Math.max(0,a-b),carry=(a,b)=>Math.floor((a+b)/10),low=(a,b)=>(a+b)%10;
 function fn(p,x,y){if(!p.length)return[[]];const[v,...rest]=p,out=[];
  for(let b=0;b<2;b++)for(let z=0;z<2;z++){const a=Math.floor(sub(sub(v+10*(b+y),x),z)/2);
   if(a<19&&carry(a,x)===b&&carry(a,z)===y&&v===low(a,x)+low(a,z))for(const tail of fn(rest,b,z))out.push([a,...tail]);}
  return out;
 }
 function fg(p,prev,x,y){if(!p.length)return[0,1].some(z=>carry(prev,z)===y)?[[]]:[];const[v,...rest]=p,out=[];
  for(let b=0;b<2;b++)for(let z=0;z<2;z++){const a=sub(sub(sub(v+10*y,prev),z)+10*b,x);
   if(a<19&&carry(a,x)===b&&carry(prev,z)===y&&v===low(a,x)+low(prev,z))for(const tail of fg(rest,a,b,z))out.push([a,...tail]);}
  return out;
 }
 function fast(p){const no=fn(p,0,0).filter(w=>w[0]>0);if(!p.length||p[0]<1||p[0]>10)return no;const a=p[0]<=9?p[0]+9:9;return no.concat(fg(p.slice(1),a,carry(a,0),1).map(w=>[a,...w]));}
 function sn(p,x,y){if(!p.length)return[[]];const[v,...rest]=p,out=[];
  for(let a=0;a<19;a++)for(let z=0;z<2;z++)if(carry(a,z)===y&&v===low(a,x)+low(a,z))for(const tail of sn(rest,carry(a,x),z))out.push([a,...tail]);return out;}
 function sg(p,prev,x,y){if(!p.length)return[0,1].some(z=>carry(prev,z)===y)?[[]]:[];const[v,...rest]=p,out=[];
  for(let a=0;a<19;a++)for(let z=0;z<2;z++)if(carry(prev,z)===y&&v===low(a,x)+low(prev,z))for(const tail of sg(rest,a,carry(a,x),z))out.push([a,...tail]);return out;}
 function slow(p){const no=sn(p,0,0).filter(w=>w[0]>0);if(!p.length||p[0]<1||p[0]>10)return no;const a=p[0]<=9?p[0]+9:9;return no.concat(sg(p.slice(1),a,carry(a,0),1).map(w=>[a,...w]));}

 const sig=w=>w.join(","),enc=w=>w.reduce((a,x)=>19*a+x,1),allowed=new Set(keys),records=new Map(previous.nodes.map(r=>[sig(r.word),r])),done=new Set(),active=new Map(),stack=[],added=[],mismatches=[];let cycle=null,cycleEntryPath=null,stopped=false,stopPath=null;
 function visit(w){const key=sig(w);if(cycle||stopped||done.has(key))return;if(active.has(key)){cycle=stack.slice(active.get(key)).concat([w]);cycleEntryPath=stack.slice(0,active.get(key)+1);return;}let node=records.get(key);if(!node){if(added.length>=limit){stopped=true;stopPath=stack.concat([w]);return;}const all=fast(w),other=slow(w),norm=ws=>JSON.stringify(ws.map(sig).sort()),agree=norm(all)===norm(other);if(!agree)mismatches.push(w);const edges=[...new Map(all.filter(q=>allowed.has(enc(q.slice(0,3)))).map(q=>[sig(q),q])).values()],blocked=all.filter(q=>!allowed.has(enc(q.slice(0,3))));node={word:w,all,edges,blocked,fast_slow_agree:agree};records.set(key,node);added.push(node);}active.set(key,stack.length);stack.push(w);const order=node.edges.slice().sort((a,b)=>enc(b)-enc(a));for(const q of order){visit(q);if(cycle||stopped)break;}stack.pop();active.delete(key);if(!cycle&&!stopped)done.add(key);}
 for(const seed of previous.seeds){visit(seed);if(cycle||stopped)break;}
 return{schema:"p196-czero-seven-depth-search-v1",parent_nodes:previous.nodes.length,seeds:previous.seeds,added,mismatches,cycle,cycleEntryPath,stopped,finished:!cycle&&!stopped,done_count:done.size,done_keys:[...done],suspended_path:stopPath,qualification:"Depth-first exploration of original-complete local7 predecessor relation filtered by original4194 heads. A cycle is a local abstraction witness only, not an actual orbit."};
};