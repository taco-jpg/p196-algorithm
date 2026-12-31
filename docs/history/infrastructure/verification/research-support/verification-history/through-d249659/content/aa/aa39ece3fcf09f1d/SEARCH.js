return function run(previous, limit) {
  const seeds=[[10,6,1,7,2,9,9],[10,6,1,7,2,9,10],[10,6,1,7,2,9,12],[10,6,1,7,2,9,13],[10,6,1,7,2,9,14],[10,6,1,16,2,9,9],[10,6,1,16,2,9,10],[10,6,1,16,2,9,12],[10,6,1,16,2,9,13],[10,6,1,16,2,9,14],[10,6,10,7,2,9,9],[10,6,10,7,2,9,10],[10,6,10,7,2,9,12],[10,6,10,7,2,9,13],[10,6,10,7,2,9,14],[10,6,10,16,2,9,9],[10,6,10,16,2,9,10],[10,6,10,16,2,9,12],[10,6,10,16,2,9,13],[10,6,10,16,2,9,14],[10,15,1,7,2,9,9],[10,15,1,7,2,9,10],[10,15,1,7,2,9,12],[10,15,1,7,2,9,13],[10,15,1,7,2,9,14],[10,15,1,16,2,9,9],[10,15,1,16,2,9,10],[10,15,1,16,2,9,12],[10,15,1,16,2,9,13],[10,15,1,16,2,9,14]];
  const bad=[[14,4,3],[14,4,12],[1,4,16],[0,13,12],[3,13,5],[3,13,7],[5,7,14],[2,13,14],[0,12,14],[0,12,16],[0,10,5],[0,15,7],[1,4,15],[14,4,4],[14,4,13],[1,4,17]];
  const sig=w=>w.join(","), badSet=new Set(bad.map(sig));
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

  const norm=ws=>JSON.stringify(ws.map(sig).sort());
  const records=new Map((previous?.nodes||[]).map(r=>[sig(r.word),r]));
  const queue=(previous?.frontier||seeds).map(w=>w.slice());
  const queued=new Set(queue.map(sig));
  let expanded=0;
  const mismatches=(previous?.mismatches||[]).slice();
  while(queue.length && expanded<limit){
    const w=queue.shift(), key=sig(w); queued.delete(key);
    if(records.has(key))continue;
    const all=fast(w), ordinary=slow(w), agrees=norm(all)===norm(ordinary);
    if(!agrees)mismatches.push({word:w,fast:all,slow:ordinary});
    const blocked=all.filter(q=>badSet.has(sig(q.slice(0,3))));
    const edges=[...new Map(all.filter(q=>!badSet.has(sig(q.slice(0,3)))).map(q=>[sig(q),q])).values()];
    records.set(key,{word:w,all,edges,blocked,fast_slow_agree:agrees});
    for(const q of edges){const k=sig(q);if(!records.has(k)&&!queued.has(k)){queue.push(q);queued.add(k);}}
    expanded++;
  }
  const nodes=[...records.values()];
  const visiting=new Map(), done=new Set(), stack=[], cycles=[];
  function visit(w){
    const k=sig(w); if(done.has(k)||!records.has(k))return;
    if(visiting.has(k)){cycles.push(stack.slice(visiting.get(k)).concat([w]));return;}
    visiting.set(k,stack.length);stack.push(w);
    for(const q of records.get(k).edges) if(cycles.length<8)visit(q);
    stack.pop();visiting.delete(k);done.add(k);
  }
  seeds.forEach(visit);
  return {schema:"p196-neutral-seven-remaining-resumable-inverse-v1",initial_cache:"0986f7fcc94ef0672df41ecad0fffee23d585d50",initial_cache_rows:31,seeds,bad,nodes,frontier:queue,
    closed:queue.length===0,expanded_this_run:expanded,mismatches,cycles,
    counts:{nodes:nodes.length,frontier:queue.length,edges:nodes.reduce((s,r)=>s+r.edges.length,0),blocked:nodes.reduce((s,r)=>s+r.blocked.length,0)},
    qualification:"Exploratory seven-prefix local relation only. Full original formula rows are retained. No actual occurrence, all-clock exclusion, finite rank bound, or Lean compilation is asserted. New Lean rows must use the original executable inverse, not trust these stored edges."};
};