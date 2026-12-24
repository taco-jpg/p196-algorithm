function predecessors(target) {
  const rows=[];
  for(const growth of [0,1]){
    const visit=(q,low,back)=>{
      const i=q.length;
      if(i===4){rows.push({source:q,carry:growth,low,back});return;}
      for(let x=i===0?1:0;x<=18;x++)for(let nextBack=0;nextBack<=1;nextBack++){
        if(Math.floor((x+nextBack)/10)!==back[i])continue;
        const nextLow=Math.floor((x+low[i])/10);
        const emitted=growth===0?(x+low[i])%10+(x+nextBack)%10:
          i===0?x%10+1:(x+low[i])%10+(q[i-1]+back[i])%10;
        if(emitted===target[i])visit(q.concat(x),low.concat(nextLow),back.concat(nextBack));
      }
    };
    visit([], [0], [growth]);
  }
  return rows;
}


function exploreZeroFive(oldFour,extraFour,oldFive){
const pred4=predecessors;
const cache4={...oldFour,...extraFour},graph={},queue=[9,10,11].map(e=>({p:[1,7,10,9,e],depth:0})),seen=new Set(queue.map(r=>r.p.join(","))),boundary=[];
let cursor=0,newFourQueries=0,reusedFourQueries=0,newFiveQueries=0,reusedFiveQueries=0;
const added4={};
function minWidth(p){for(let w=5;w<=10;w++){let ok=true;for(let i=0;i<5;i++){const j=w-1-i;if(j<5&&p[i]!==p[j])ok=false;if(j===i&&p[i]%2)ok=false;}if(ok)return w;}throw Error("width");}
function query(p){const key=p.join(",");if(oldFive[key]){reusedFiveQueries++;return oldFive[key].rows;}newFiveQueries++;const k4=p.slice(0,4).join(",");let rr=cache4[k4]?.rows;if(rr)reusedFourQueries++;else{rr=pred4(p.slice(0,4));newFourQueries++;cache4[k4]={rows:rr};added4[k4]=cache4[k4];}const rows=[];for(const r of rr)for(let x=0;x<=18;x++)for(let b=0;b<=1;b++){if(Math.floor((x+b)/10)!==r.back[4])continue;const emitted=r.carry===0?(x+r.low[4])%10+(x+b)%10:(x+r.low[4])%10+(r.source[3]+r.back[4])%10;if(emitted!==p[4])continue;rows.push({source:r.source.concat(x),carry:r.carry,low:r.low.concat(Math.floor((x+r.low[4])/10)),back:r.back.concat(b)});}return rows;}
while(cursor<queue.length&&Object.keys(graph).length<2000){const row=queue[cursor++],k=row.p.join(",");if(row.depth>=10){boundary.push({key:k,reason:"depth"});continue;}const width=minWidth(row.p);if(width===5){boundary.push({key:k,reason:"short-width"});continue;}const rows=query(row.p),sources=[...new Set(rows.map(r=>r.source.join(",")))];graph[k]={target:row.p,depth:row.depth,minimum_admissible_width:width,rows,sources};for(const s of sources)if(!seen.has(s)){seen.add(s);queue.push({p:s.split(",").map(Number),depth:row.depth+1});}}
const done=new Map(),active=new Set(),stack=[],cycles=[];function visit(k){if(active.has(k)){cycles.push(stack.slice(stack.indexOf(k)).concat(k));return null;}if(done.has(k))return done.get(k);if(!graph[k])return null;active.add(k);stack.push(k);let h=0;for(const s of graph[k].sources){const z=visit(s);if(z===null)h=null;else if(h!==null)h=Math.max(h,z+1);}stack.pop();active.delete(k);done.set(k,h);return h;}
const rootRanks=[9,10,11].map(e=>({root:[1,7,10,9,e],rank:visit([1,7,10,9,e].join(","))}));
return{status:"COMPUTATIONAL_ONLY",scope:"Three candidate fifth prefixes from existing zero-seven local support; no actual physical fifth coverage assumed",graph,queue,cursor,boundary,unexpanded:queue.filter(x=>!graph[x.p.join(",")]),rootRanks,cycles,added4,newFourQueries,reusedFourQueries,newFiveQueries,reusedFiveQueries,maxDepth:10,maxExpanded:2000};
}