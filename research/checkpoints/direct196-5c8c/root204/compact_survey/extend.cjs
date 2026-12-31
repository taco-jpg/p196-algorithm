return function extend(graph,keys,early,budget,roots){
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

 const enc=w=>w.reduce((a,x)=>19*a+x,1),dec=c=>{let w=[];for(let i=0;i<6;i++){w.push(c%19);c=Math.floor(c/19);}return w.reverse();},record=new Map(graph.rows.map(r=>[r[0],r])),allowed=new Set(keys),initial=new Set(early.map(e=>e.code)),queued=new Set(),queue=[],parent=new Map();
 function discover(c,from){if(queued.has(c))return;queued.add(c);parent.set(c,from);const r=record.get(c);if(r){for(const q of r[1])discover(q,c);}else queue.push(c);}
 roots.forEach(c=>discover(c,null));let cursor=0,hit=null;const rows=[];
 while(cursor<queue.length&&rows.length<budget){const c=queue[cursor++];if(record.has(c))continue;const all=[...new Set(fast(dec(c)).map(enc))],safe=all.filter(q=>allowed.has(Math.floor(q/6859))),bad=[...new Set(all.filter(q=>!allowed.has(Math.floor(q/6859))).map(q=>Math.floor(q/6859)))],r=[c,safe,bad];rows.push(r);record.set(c,r);if(initial.has(c)){hit=c;break;}for(const q of safe){discover(q,c);if(initial.has(q)){hit=q;break;}}if(hit!==null)break;}
 let path=null;if(hit!==null){path=[];for(let c=hit;c!==null;c=parent.get(c)){path.push(c);if(c===undefined)throw Error("missing path parent");}path.reverse();}
 return{schema:"p196-six-prefix-compact-extension-v1",k:6,roots,old_nodes:graph.rows.length,rows,frontier:queue.slice(cursor).filter(c=>!record.has(c)),early_hit:hit,early_path:path,original_fast_source:"a5e80f654296ce09aae0d129ece2f3448e74c8b4",qualification:"New nodes only. The unchanged original fast inverse is reused; no original orbit or invariant is regenerated. No actual reachability or finite closure is claimed."};
};