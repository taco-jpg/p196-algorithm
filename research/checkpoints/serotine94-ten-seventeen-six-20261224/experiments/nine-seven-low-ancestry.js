// Prior four-column data: Git c8eabeb046a33727b7c9c838b6694df4f92fe0aa.
export function refineLowFuture(PRIOR) {
"use strict";
// Necessary local prefix extension only. Reuse the previously saved four-column
// inverse graph. Seven specified six-column targets, at most five supplied
// incoming edges. No whole-word realizability or ordinary-seed search.
function extendFixedHead(target, edge) {
  let states=[{q:[],low:0,high:edge.g}];
  for(let i=0;i<target.length;i++) {
    const next=[];
    for(const s of states) {
      const values=i<4?[edge.q[i]]:Array.from({length:19},(_,n)=>n);
      for(const a of values) for(let inlet=0;inlet<=1;inlet++) {
        if(Math.floor((a+inlet)/10)!==s.high) continue;
        const emission=edge.g===0
          ?(a+s.low)%10+(a+inlet)%10
          :i===0?1+a%10:(a+s.low)%10+(s.q[i-1]+s.high)%10;
        if(emission===target[i]) next.push({
          q:[...s.q,a],low:Math.floor((a+s.low)/10),high:inlet
        });
      }
    }
    states=next;
  }
  return states.map(s=>({q:s.q,g:edge.g,reflected6:s.high,low6:s.low}));
}
const roots=[
 {name:"6313-fourth10",q:[6,3,13,10,16,14],reflected6:0},
 {name:"6313-fourth15-sixth9",q:[6,3,13,15,6,9],reflected6:1},
 {name:"6313-fourth15-sixth14",q:[6,3,13,15,6,14],reflected6:1},
 {name:"683-fourth11-sixth9",q:[6,8,3,11,6,9],reflected6:1,actualFirstHead:[15,11,1,9]},
 {name:"683-fourth11-sixth14",q:[6,8,3,11,6,14],reflected6:1,actualFirstHead:[15,11,1,9]},
 {name:"688-fourth5-sixth4",q:[6,8,8,5,17,4],reflected6:0},
 {name:"688-fourth5-sixth9",q:[6,8,8,5,17,9],reflected6:0}
];
const prior=new Map(PRIOR.edges), results=[],visited=new Map(),missing=[];
for(const root of roots) {
  let paths=[{q:root.q,path:[]}],levels=[];
  for(let depth=1;depth<=5;depth++) {
    const next=[];
    for(const item of paths) {
      if(item.q[0]===1 && item.q[1]>item.q[2]+2) continue;
      const key=item.q.slice(0,4).join(",");
      let edges=prior.get(key);
      if(!edges){missing.push({depth,target:item.q});continue;}
      if(depth===1&&root.actualFirstHead)edges=edges.filter(e=>e.g===1&&e.q.join(",")===root.actualFirstHead.join(","));
      const incoming=edges.flatMap(edge=>extendFixedHead(item.q,edge));
      visited.set(item.q.join(","),incoming);
      for(const e of incoming)next.push({q:e.q,path:[...item.path,{target:item.q,...e}]});
    }
    const unique=new Map(next.map(x=>[JSON.stringify(x),x]));
    paths=[...unique.values()];
    levels.push({depth,pathCount:paths.length,headCount:new Set(paths.map(p=>p.q.join(","))).size,paths});
    if(paths.length===0)break;
  }
  results.push({root,levels});
}
return {status:"BOUNDED_NECESSARY_PREFIX_EXTENSION_SOURCE_ONLY",maxSuppliedIncomingEdges:5,
 priorFourColumnGraphReused:true,missing,results,visited:[...visited]};

}
