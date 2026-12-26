"use strict";
// New two-cell extension of every saved phase36 fifth13 prefix.
// No earlier transition or prior graph is rerun.
function makePrefixModel(){const rows=[[17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13],[12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17,11],[6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15,4],[10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8,10],[2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18,1],[3,2,7,10,8,8,9,5,17,11,12,11,4,5,12,10,7,8,12,10],[7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5,1],[8,11,10,6,8,15,16,11,8,10,10,9,13,1,7,6,7,14,13,6]];
const norm=(xs,c)=>{const ys=[];for(const x of xs){ys.push((x+c)%10);c=Math.floor((x+c)/10);}return[ys,c];};
const leftRow=t=>rows[t%8],cut=t=>Math.floor((t+3)/4),advance=t=>t%4===0?1:0,clock=t=>t%2===0?1:0;
const leftLow=(t,j)=>{const r=leftRow(t),c=norm([...r,...r],0)[1];return norm(r.slice(0,j%20),c)[1];};
const leftHigh=(t,j)=>{const r=leftRow(t),v=[...r].reverse(),c=norm([...v,...v],0)[1];return norm(r.slice(j%20).reverse(),c)[1];};
const leftHighDigit=(t,j)=>(leftRow(t)[j%20]+leftHigh(t,j+1))%10;
const headDomain=t=>({25:[6,8],26:[12,17],27:[9,14],45:[4,9]}[t%80]||[leftRow(t)[cut(t)%20]]);
const raw=(t,q,c)=>{const low=norm(q,leftLow(t,cut(t)))[0],high=norm([...q].reverse(),c)[0].reverse();return q.map((_,i)=>low[i]+(clock(t)===0?high[i]:i===0?leftHighDigit(t,cut(t)+19):high[i-1]));};
const next=(t,q,c)=>{if(t>=240||q.length===0||q.some(x=>x<0||x>18)||c<0||c>1||norm([...q].reverse(),c)[1]!==leftHigh(t,cut(t)))return null;const r=raw(t,q,c);if(advance(t)===1&&r[0]!==leftRow((t+1)%240)[cut(t)%20])return null;const dst=advance(t)===1?r.slice(1):r;if(dst.some(x=>x>18))return null;return dst;};
return{norm,leftRow,cut,advance,clock,leftLow,leftHigh,leftHighDigit,headDomain,raw,next};}
const TERMINAL_DOMAINS={"45":[[4,5,9,10],[4,5,9,12],[4,5,9,13],[4,5,10,4],[4,5,10,9],[4,5,12,0],[4,5,12,4],[4,5,12,5],[4,5,12,9],[4,5,12,10],[4,5,12,14],[4,5,14,9],[4,5,14,10],[4,5,14,12],[4,5,16,10],[4,5,16,14],[4,5,16,15],[4,5,17,0],[4,5,17,4],[4,5,17,9],[4,7,12,1],[4,7,12,2],[4,7,12,6],[4,7,12,12],[4,7,12,14],[4,7,12,16],[4,7,12,17],[4,7,12,18],[4,7,13,1],[4,7,13,2],[4,7,13,3],[4,7,13,4],[4,7,13,6],[4,7,13,8],[4,7,13,9],[4,7,14,4],[4,7,14,9],[4,7,16,9],[4,7,16,11],[4,7,16,12],[4,7,16,14],[4,7,16,16],[4,7,17,2],[4,7,17,6],[4,7,17,7],[4,7,17,8],[4,7,17,11],[4,7,17,12],[4,7,17,13],[4,7,17,16],[4,7,17,18],[9,5,0,4],[9,5,2,0],[9,5,2,1],[9,5,2,5],[9,5,2,10],[9,5,2,15],[9,5,4,10],[9,5,4,12],[9,5,4,13],[9,5,6,10],[9,5,6,11],[9,5,6,15],[9,5,7,0],[9,5,7,4],[9,5,7,5],[9,7,2,0],[9,7,2,2],[9,7,2,6],[9,7,2,7],[9,7,2,9],[9,7,2,12],[9,7,2,13],[9,7,2,14],[9,7,2,17],[9,7,3,2],[9,7,3,4],[9,7,3,6],[9,7,3,7],[9,7,3,8],[9,7,3,9],[9,7,4,4],[9,7,6,9],[9,7,6,10],[9,7,6,12],[9,7,6,14],[9,7,6,16],[9,7,6,17],[9,7,7,2],[9,7,7,3],[9,7,7,7],[9,7,7,9],[9,7,7,12],[9,7,7,14],[9,7,7,16],[9,7,7,17],[9,7,7,18]],"46":[[9,11,0,9],[9,11,4,1],[9,11,4,2],[9,11,4,10],[9,11,4,11],[9,11,5,0],[9,11,5,1],[9,11,5,10],[9,11,9,0],[9,11,9,1],[9,11,9,5],[9,11,9,6],[9,11,13,1],[9,11,13,2],[9,11,13,10],[9,11,13,11],[9,11,14,0],[9,11,14,1],[9,11,14,9],[9,11,14,10],[9,15,4,0],[9,15,4,4],[9,15,4,5],[9,15,4,13],[9,15,4,14],[9,15,5,5],[9,15,5,6],[9,15,5,9],[9,15,5,14],[9,15,5,15],[9,15,5,18],[9,15,6,4],[9,15,6,5],[9,15,6,8],[9,15,6,9],[9,15,6,13],[9,15,6,14],[9,15,6,17],[9,15,6,18],[9,15,8,9],[9,15,13,0],[9,15,13,4],[9,15,13,5],[9,15,13,9],[9,15,13,13],[9,15,13,14],[9,15,14,5],[9,15,14,6],[9,15,14,14],[9,15,14,15],[9,15,14,18],[9,15,15,4],[9,15,15,5],[9,15,15,8],[9,15,15,13],[9,15,15,14],[9,15,15,17],[9,15,15,18]],"47":[[13,1,1,10],[13,1,1,11],[13,1,1,15],[13,1,1,16],[13,1,2,10],[13,1,6,5],[13,1,6,6],[13,1,7,5],[13,1,7,6],[13,5,10,4],[13,5,10,8],[13,5,10,9],[13,5,11,10],[13,5,11,11],[13,5,11,14],[13,5,11,15],[13,5,12,10],[13,5,12,11],[13,5,12,14],[13,5,12,15],[13,5,12,16],[13,5,14,18]],"48":[[7,3,3,1],[7,3,3,2],[7,3,3,3],[7,3,3,10],[7,3,3,11],[7,3,3,12],[7,3,5,1],[7,3,12,10],[7,3,12,11],[7,3,12,12],[7,3,14,10],[7,3,14,11],[7,3,14,12],[7,3,14,13],[7,12,0,9],[7,12,0,18],[7,12,3,1],[7,12,3,2],[7,12,3,3],[7,12,3,10],[7,12,3,11],[7,12,3,12],[7,12,5,1],[7,12,5,2],[7,12,5,3],[7,12,5,4],[7,12,5,10],[7,12,5,11],[7,12,5,12],[7,12,5,13],[7,12,9,18]],"49":[[10,3,9],[10,6,4],[10,6,5],[10,6,6],[10,8,6],[10,8,7],[10,8,8],[10,8,9]],"50":[[0,8,9],[0,13,9],[0,13,10],[0,13,12],[0,17,12],[0,17,14],[0,17,16],[0,17,18]],"51":[[6,4,3],[6,4,5],[6,4,7],[6,8,11],[6,8,13],[6,8,15],[6,8,17]],"52":[[13,8,6],[13,8,11],[13,8,15],[13,17,2],[13,17,6],[13,17,11],[13,17,15]],"53":[[12,10],[12,14]]};
const PAIR_DOMAIN=[[10,2],[10,4],[10,5],[10,6],[10,7],[14,10],[14,11],[14,12],[14,14],[14,15]];

function runPhase36ThirteenTwo(root) {
  if(root.schema!=="p196-original-n12-phase36-thirteen-fifteen-data-v1")
    throw new Error("Unexpected parent schema");
  const parent=root.early[root.early.length-1];
  if(parent.phase!==36||parent.states.length!==598)
    throw new Error("Unexpected complete phase36 boundary");
  const base=parent.states.map((q,index)=>({q,index})).filter(x=>x.q[4]===13);
  if(base.length!==66||base.some(x=>x.q.length!==7))
    throw new Error("Unexpected complete thirteen branch");
  const M=makePrefixModel();
  const ds=Object.fromEntries(Object.entries(TERMINAL_DOMAINS).map(([s,qs])=>
    [s,new Set(qs.map(q=>q.join(",")))]));
  const ps=new Set(PAIR_DOMAIN.map(q=>q.join(",")));
  const seed_origins=[],seeds=[];
  for(const x of base)for(let eighth=0;eighth<19;eighth++)
    for(let ninth=0;ninth<19;ninth++) {
      seed_origins.push({parent_phase36_index:x.index,eighth,ninth});
      seeds.push([...x.q,eighth,ninth]);
    }
  let states=seeds,totalStates=states.length,totalEdges=0;
  const stages=[{phase:36,states,edges:[]}],counts=[];
  for(let t=36;t<65;t++){
    const n=t+1,map=new Map(),raw=[];
    const rejected={physical:0,head:0,terminal:0,pair:0};
    for(let i=0;i<states.length;i++)for(let c=0;c<2;c++){
      const q=M.next(t,states[i],c);
      if(q===null){rejected.physical++;continue;}
      if(!M.headDomain(n).includes(q[0])){rejected.head++;continue;}
      if(n>=45&&n<=53){
        const k=n<=48?4:n<=52?3:2;
        if(q.length<k)throw new Error("Insufficient observed terminal width");
        if(!ds[n].has(q.slice(0,k).join(","))){rejected.terminal++;continue;}
      }
      if(n===53&&!ps.has(q.slice(1,3).join(","))){rejected.pair++;continue;}
      const key=q.join(",");
      map.set(key,q);raw.push([i,c,key]);
      if(map.size>100000||raw.length>200000)throw new Error("Stage quota exceeded");
    }
    states=[...map.values()].sort((a,b)=>{
      for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;
    });
    const ix=new Map(states.map((q,i)=>[q.join(","),i]));
    const edges=raw.map(([i,c,key])=>[i,c,ix.get(key)]);
    totalStates+=states.length;totalEdges+=edges.length;
    if(totalStates>500000||totalEdges>1000000)throw new Error("Total quota exceeded");
    stages.push({phase:n,states,edges});
    counts.push({phase:n,states:states.length,edges:edges.length,rejected});
  }
  let alive=new Set(states.map((_,i)=>i));
  const backwards=[{phase:65,indices:[...alive]}];
  for(let i=stages.length-1;i>0;i--){
    alive=new Set(stages[i].edges.filter(e=>alive.has(e[2])).map(e=>e[0]));
    backwards.push({phase:stages[i-1].phase,indices:[...alive].sort((a,b)=>a-b)});
  }
  return {
    schema:"p196-phase36-thirteen-two-cell-forward-data-v1",
    status:"COMPUTATIONAL_EVIDENCE_NOT_LEAN",
    parent_boundary:"all66 fifth13 rows in all598 phase36 early rows",
    seed_origins,stages,counts,backward:backwards.reverse(),
    surviving_seeds:[...alive].sort((a,b)=>a-b).map(i=>seeds[i]),
    total_states:totalStates,total_edges:totalEdges,
    original_parent_model_reevaluated:false,
    phase36_fifteen_assumed:false,
    phase45_survivor_profile_assumed:false,
    generic_phase53_census:false,
    Lean_invocations:0,global_claim:false
  };
}
if(typeof module!=="undefined"){
  module.exports={runPhase36ThirteenTwo};
  if(require.main===module){
    const fs=require("fs");
    const root=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
    process.stdout.write(JSON.stringify(runPhase36ThirteenTwo(root))+"\n");
  }
}
