function noOverflowPred(p,x,y){
 if(p.length===0)return [[]];
 const out=[];
 for(let a=0;a<19;a++)for(let z=0;z<2;z++){
  if(Math.floor((a+z)/10)===y && p[0]===(a+x)%10+(a+z)%10){
   for(const t of noOverflowPred(p.slice(1),Math.floor((a+x)/10),z))out.push([a,...t]);
  }
 }
 return out;
}
function overflowTailPred(p,prev,x,y){
 if(p.length===0)return [0,1].some(z=>Math.floor((prev+z)/10)===y)?[[]]:[];
 const out=[];
 for(let a=0;a<19;a++)for(let z=0;z<2;z++){
  if(Math.floor((prev+z)/10)===y && p[0]===(a+x)%10+(prev+z)%10){
   for(const t of overflowTailPred(p.slice(1),a,Math.floor((a+x)/10),z))out.push([a,...t]);
  }
 }
 return out;
}
function predecessors(p){
 const noGrowth=noOverflowPred(p,0,0).filter(s=>s[0]>0);
 let growth=[];
 if(p.length>0 && p[0]>0 && p[0]<=10){
  const a=p[0]<=9?p[0]+9:9;
  growth=overflowTailPred(p.slice(1),a,Math.floor(a/10),1).map(t=>[a,...t]);
 }
 return {noGrowth,growth};
}

const query={"root":[10,17,1],"node_cap":1000,"source_commit":"b0eb9317bad27bc4736e7201840eb21cb7fd3e7d","source_path":"lean/P196/Agent104P620Witness/PrefixInverse.lean","algorithm":"literal arithmetic port of existing noOverflowPred/overflowTailPred/prefixPredecessors; each distinct target evaluated once"};

const nodes={},depths={},queue=[query.root];depths[query.root.join(",")]=0;
let index=0;
while(index<queue.length&&index<query.node_cap){
 const p=queue[index++],key=p.join(","),r=predecessors(p);nodes[key]=r;
 for(const s of [...r.noGrowth,...r.growth]){
  const k=s.join(",");
  if(depths[k]===undefined){depths[k]=depths[key]+1;queue.push(s);}
 }
}
console.log(JSON.stringify({query,nodes,depths,processed:index,discovered:queue.length,
 complete:index===queue.length,remaining:queue.slice(index)},null,2));
