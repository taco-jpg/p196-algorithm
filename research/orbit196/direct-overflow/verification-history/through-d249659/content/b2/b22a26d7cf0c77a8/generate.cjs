return function generate(){
 const bad=[[14,4,3],[14,4,12],[1,4,16],[0,13,12],[3,13,5],[3,13,7],[5,7,14],[2,13,14],[0,12,14],[0,12,16],[0,10,5],[0,15,7],[1,4,15],[14,4,4],[14,4,13],[1,4,17]];
 const seeds=[[12,6,15,13,5,15],[12,6,15,13,14,6],[12,6,15,13,14,15]],sig=w=>w.join(","),badSet=new Set(bad.map(sig));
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
 const norm=ws=>JSON.stringify(ws.map(sig).sort()),records=new Map(),queue=seeds.slice(),comparison=[];
 while(queue.length){const w=queue.shift(),key=sig(w);if(records.has(key))continue;
  const all=fast(w),ordinary=slow(w);comparison.push({word:w,agree:norm(all)===norm(ordinary)});
  const edges=[...new Map(all.filter(q=>!badSet.has(sig(q.slice(0,3)))).map(q=>[sig(q),q])).values()];
  records.set(key,{word:w,all_count:all.length,edges,blocked:all.filter(q=>badSet.has(sig(q.slice(0,3))))});
  queue.push(...edges);if(records.size>10000)throw Error("unexpected expansion");
 }
 const ranks=new Map(),visiting=new Set();
 function rank(w){const k=sig(w);if(ranks.has(k))return ranks.get(k);if(visiting.has(k))throw Error("cycle "+k);visiting.add(k);const r=records.get(k);let v=0;for(const q of r.edges)v=Math.max(v,rank(q)+1);visiting.delete(k);ranks.set(k,v);return v;}
 seeds.forEach(rank);const wordCode=w=>w.reduce((a,x)=>19*a+x,1);
 const nodes=[...records.values()].map(r=>({...r,rank:rank(r.word),key:wordCode(r.word)})).sort((a,b)=>a.key-b.key);
 function tree(rs){if(!rs.length)return".empty";const i=Math.floor(rs.length/2),r=rs[i];return"(.node "+r.key+" ["+r.word.join(",")+"] "+r.rank+" "+tree(rs.slice(0,i))+" "+tree(rs.slice(i+1))+")";}
 const leanTree=tree(nodes),checks=[{name:"fast equals original inverse on every new node",pass:comparison.every(x=>x.agree)},{name:"338 unique nodes",pass:nodes.length===338},{name:"first root rank12",pass:rank(seeds[0])===12},{name:"all three seed ranks<=12",pass:seeds.every(w=>rank(w)<=12)},{name:"all words length6",pass:nodes.every(r=>r.word.length===6)},{name:"all edge ranks decrease",pass:nodes.every(r=>r.edges.every(q=>rank(q)<r.rank))}];
 return {schema:"p196-third-one-closed-rank-certificate-generator-v1",seeds,bad,nodes,leanTree,comparison,checks,checked:checks.length,failed:checks.filter(x=>!x.pass).length,
 qualification:"Untrusted new certificate generator. It reuses original inverse formulas only for generation; the Lean certificate checks complete original fastPrefixPredecessors rows. No original invariant or orbit regeneration."};
};