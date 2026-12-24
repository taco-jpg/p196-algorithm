export function continueSix(g,prior,maxDepth=22,maxExpanded=30000){
 const roots=prior.roots,cache={},graph=JSON.parse(JSON.stringify(prior.graph)),queue=prior.queue.map(x=>({p:x.p.slice(),depth:x.depth})),seen=new Set(queue.map(x=>x.p.join(',')));
 let cursor=queue.findIndex(x=>!graph[x.p.join(',')]),fresh=0,reused=0,count=Object.keys(graph).length;const missingFive=[],shortBoundary=[];if(cursor<0)cursor=queue.length;
 while(cursor<queue.length&&count<maxExpanded){const {p,depth}=queue[cursor++],k=p.join(",");if(graph[k]||depth>=maxDepth)continue;
 let width=6;for(;width<=12;width++)if(p.every((v,i)=>{const j=width-1-i;return(j>=6||v===p[j])&&(i!==j||v%2===0)}))break;
 if(width===6){shortBoundary.push(k);continue;}let rows=cache[k];
 if(rows)reused++;else{rows=[];const old=g[p.slice(0,5).join(",")];if(!old){missingFive.push(k);continue;}fresh++;
 for(const r of old.rows)for(let x=0;x<=18;x++)for(let b=0;b<=1;b++){if(Math.floor((x+b)/10)!==r.back[5])continue;const z=r.carry===0?(x+r.low[5])%10+(x+b)%10:(x+r.low[5])%10+(r.source[4]+r.back[5])%10;if(z===p[5])rows.push({source:r.source.concat(x),carry:r.carry,low:r.low.concat(Math.floor((x+r.low[5])/10)),back:r.back.concat(b)});}}
 const sources=[...new Set(rows.map(r=>r.source.join(",")))];graph[k]={target:p,depth,minimum_admissible_width:width,rows,sources};count++;
 for(const s of sources)if(!seen.has(s)){seen.add(s);queue.push({p:s.split(",").map(Number),depth:depth+1});}}
 function report(p){const visited=new Set(),active=new Set(),frontier=new Set(),empty=new Set(),heights={};let cycle=false;function go(k){if(active.has(k)){cycle=true;return 0;}if(visited.has(k))return heights[k]||0;visited.add(k);active.add(k);let h=0;const n=graph[k];if(!n)frontier.add(k);else if(!n.rows.length)empty.add(k);else for(const s of n.sources)h=Math.max(h,1+go(s));active.delete(k);heights[k]=h;return h;}const height=go(p.join(","));return{root:p,nodes:visited.size,cycle,boundary:[...frontier],empty:[...empty],height,closed_acyclic_empty:!cycle&&!frontier.size};}
 return{status:"COMPUTATIONAL_SIX_PREFIX_ANCESTRY_ONLY",roots,maxDepth,maxExpanded,continuation_of:'0fd7a20c756161e803f2c928aee9b6f6f5aa65e2',oldExpanded:prior.expanded,missingFive,shortBoundary,graph,queue,cursor,newSixQueries:fresh,reusedInitialSix:reused,newFiveQueries:0,newFourQueries:0,newOrbitSteps:0,expanded:Object.keys(graph).length,seen:seen.size,boundary:[...seen].filter(k=>!graph[k]),rootReports:roots.map(report)};
}
