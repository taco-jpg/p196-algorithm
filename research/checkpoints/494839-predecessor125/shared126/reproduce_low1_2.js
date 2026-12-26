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

function z5Forward(M,seeds,domains,pairs,stop){
 const ds=Object.fromEntries(Object.entries(domains).map(([s,qs])=>[s,new Set(qs.map(q=>q.join(",")))])),ps=new Set(pairs.map(p=>p.join(",")));
 let states=seeds;const stages=[{phase:21,states,edges:[]}],counts=[];
 for(let t=21;t<stop;t++){
  const n=t+1,map=new Map(),raw=[];let rejected=0;
  for(let i=0;i<states.length;i++)for(let c=0;c<2;c++){
   const q=M.next(t,states[i],c);if(!q)continue;
   let ok=M.headDomain(n).includes(q[0])&&(n!==27||q[6]!==10)&&(n!==36||(q[4]===15&&q[5]===15&&q[6]===0))&&(n!==37||q.slice(0,6).join(",")==="12,11,4,7,12,6")&&(n!==45||q.slice(0,4).join(",")==="4,5,12,14")&&(n!==49||["10,8,8","10,8,9"].includes(q.slice(0,3).join(",")))&&(n!==53||q[2]!==6);
   
   
   if(!ok){rejected++;continue;}const key=q.join(",");map.set(key,q);raw.push([i,c,key]);
  }
  states=[...map.values()].sort((a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;});
  const ix=new Map(states.map((q,i)=>[q.join(","),i])),edges=raw.map(([i,c,k])=>[i,c,ix.get(k)]);
  stages.push({phase:n,states,edges});counts.push({phase:n,states:states.length,edges:edges.length,rejected});
 }
 let alive=new Set(states.map((_,i)=>i));const back=[{phase:stop,indices:[...alive]}];
 for(let i=stages.length-1;i>0;i--){alive=new Set(stages[i].edges.filter(e=>alive.has(e[2])).map(e=>e[0]));back.push({phase:stages[i-1].phase,indices:[...alive].sort((a,b)=>a-b)});}
 return{stages,counts,backward:back.reverse(),survivingSeeds:[...alive].sort((a,b)=>a-b).map(i=>seeds[i])};
}
function earlierLowCyclicTwelve(M,seeds,domains,pairs,stop){
 const ds=Object.fromEntries(Object.entries(domains).map(([s,qs])=>[s,new Set(qs.map(q=>q.join(",")))])),ps=new Set(pairs.map(p=>p.join(",")));
 const cm=new Map();function cyclic(k,t,q){if(k===0)return true;const key=k+"|"+t+"|"+q.join(",");if(cm.has(key))return cm.get(key);for(let c=0;c<2;c++){const v=M.next(t,q,c);if(v&&M.headDomain((t+1)%240).includes(v[0])&&cyclic(k-1,(t+1)%240,v)){cm.set(key,true);return true;}}cm.set(key,false);return false;}
 let states=seeds;const stages=[{phase:21,states,edges:[]}],counts=[];
 for(let t=21;t<stop;t++){
  const n=t+1,map=new Map(),raw=[];let rejected=0;
  for(let i=0;i<states.length;i++)for(let c=0;c<2;c++){
   const q=M.next(t,states[i],c);if(!q)continue;
   let ok=M.headDomain(n).includes(q[0])&&(n!==27||q[6]!==10)&&(n!==36||(q[4]===15&&q[5]===15&&q[6]===0))&&(n!==37||q.slice(0,6).join(",")==="12,11,4,7,12,6")&&(n!==45||q.slice(0,4).join(",")==="4,5,12,14")&&(n!==49||["10,8,8","10,8,9"].includes(q.slice(0,3).join(",")))&&(n!==53||q[2]!==6);
   if(ok&&n>=45){const k=n<=48?4:n<=52?3:2;ok=ds[n].has(q.slice(0,k).join(","));}
   if(ok&&n===53)ok=ps.has(q.slice(1,3).join(","));
   if(n===53 && !cyclic(12,53,q.slice(0,5)))ok=false;
   if(!ok){rejected++;continue;}const key=q.join(",");map.set(key,q);raw.push([i,c,key]);
  }
  states=[...map.values()].sort((a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;});
  const ix=new Map(states.map((q,i)=>[q.join(","),i])),edges=raw.map(([i,c,k])=>[i,c,ix.get(k)]);
  stages.push({phase:n,states,edges});counts.push({phase:n,states:states.length,edges:edges.length,rejected});
 }
 let alive=new Set(states.map((_,i)=>i));const back=[{phase:stop,indices:[...alive]}];
 for(let i=stages.length-1;i>0;i--){alive=new Set(stages[i].edges.filter(e=>alive.has(e[2])).map(e=>e[0]));back.push({phase:stages[i-1].phase,indices:[...alive].sort((a,b)=>a-b)});}
 return{stages,counts,backward:back.reverse(),survivingSeeds:[...alive].sort((a,b)=>a-b).map(i=>seeds[i])};
}
const TERMINAL_DOMAINS={"45":[[4,5,9,10],[4,5,9,12],[4,5,9,13],[4,5,10,4],[4,5,10,9],[4,5,12,0],[4,5,12,4],[4,5,12,5],[4,5,12,9],[4,5,12,10],[4,5,12,14],[4,5,14,9],[4,5,14,10],[4,5,14,12],[4,5,16,10],[4,5,16,14],[4,5,16,15],[4,5,17,0],[4,5,17,4],[4,5,17,9],[4,7,12,1],[4,7,12,2],[4,7,12,6],[4,7,12,12],[4,7,12,14],[4,7,12,16],[4,7,12,17],[4,7,12,18],[4,7,13,1],[4,7,13,2],[4,7,13,3],[4,7,13,4],[4,7,13,6],[4,7,13,8],[4,7,13,9],[4,7,14,4],[4,7,14,9],[4,7,16,9],[4,7,16,11],[4,7,16,12],[4,7,16,14],[4,7,16,16],[4,7,17,2],[4,7,17,6],[4,7,17,7],[4,7,17,8],[4,7,17,11],[4,7,17,12],[4,7,17,13],[4,7,17,16],[4,7,17,18],[9,5,0,4],[9,5,2,0],[9,5,2,1],[9,5,2,5],[9,5,2,10],[9,5,2,15],[9,5,4,10],[9,5,4,12],[9,5,4,13],[9,5,6,10],[9,5,6,11],[9,5,6,15],[9,5,7,0],[9,5,7,4],[9,5,7,5],[9,7,2,0],[9,7,2,2],[9,7,2,6],[9,7,2,7],[9,7,2,9],[9,7,2,12],[9,7,2,13],[9,7,2,14],[9,7,2,17],[9,7,3,2],[9,7,3,4],[9,7,3,6],[9,7,3,7],[9,7,3,8],[9,7,3,9],[9,7,4,4],[9,7,6,9],[9,7,6,10],[9,7,6,12],[9,7,6,14],[9,7,6,16],[9,7,6,17],[9,7,7,2],[9,7,7,3],[9,7,7,7],[9,7,7,9],[9,7,7,12],[9,7,7,14],[9,7,7,16],[9,7,7,17],[9,7,7,18]],"46":[[9,11,0,9],[9,11,4,1],[9,11,4,2],[9,11,4,10],[9,11,4,11],[9,11,5,0],[9,11,5,1],[9,11,5,10],[9,11,9,0],[9,11,9,1],[9,11,9,5],[9,11,9,6],[9,11,13,1],[9,11,13,2],[9,11,13,10],[9,11,13,11],[9,11,14,0],[9,11,14,1],[9,11,14,9],[9,11,14,10],[9,15,4,0],[9,15,4,4],[9,15,4,5],[9,15,4,13],[9,15,4,14],[9,15,5,5],[9,15,5,6],[9,15,5,9],[9,15,5,14],[9,15,5,15],[9,15,5,18],[9,15,6,4],[9,15,6,5],[9,15,6,8],[9,15,6,9],[9,15,6,13],[9,15,6,14],[9,15,6,17],[9,15,6,18],[9,15,8,9],[9,15,13,0],[9,15,13,4],[9,15,13,5],[9,15,13,9],[9,15,13,13],[9,15,13,14],[9,15,14,5],[9,15,14,6],[9,15,14,14],[9,15,14,15],[9,15,14,18],[9,15,15,4],[9,15,15,5],[9,15,15,8],[9,15,15,13],[9,15,15,14],[9,15,15,17],[9,15,15,18]],"47":[[13,1,1,10],[13,1,1,11],[13,1,1,15],[13,1,1,16],[13,1,2,10],[13,1,6,5],[13,1,6,6],[13,1,7,5],[13,1,7,6],[13,5,10,4],[13,5,10,8],[13,5,10,9],[13,5,11,10],[13,5,11,11],[13,5,11,14],[13,5,11,15],[13,5,12,10],[13,5,12,11],[13,5,12,14],[13,5,12,15],[13,5,12,16],[13,5,14,18]],"48":[[7,3,3,1],[7,3,3,2],[7,3,3,3],[7,3,3,10],[7,3,3,11],[7,3,3,12],[7,3,5,1],[7,3,12,10],[7,3,12,11],[7,3,12,12],[7,3,14,10],[7,3,14,11],[7,3,14,12],[7,3,14,13],[7,12,0,9],[7,12,0,18],[7,12,3,1],[7,12,3,2],[7,12,3,3],[7,12,3,10],[7,12,3,11],[7,12,3,12],[7,12,5,1],[7,12,5,2],[7,12,5,3],[7,12,5,4],[7,12,5,10],[7,12,5,11],[7,12,5,12],[7,12,5,13],[7,12,9,18]],"49":[[10,3,9],[10,6,4],[10,6,5],[10,6,6],[10,8,6],[10,8,7],[10,8,8],[10,8,9]],"50":[[0,8,9],[0,13,9],[0,13,10],[0,13,12],[0,17,12],[0,17,14],[0,17,16],[0,17,18]],"51":[[6,4,3],[6,4,5],[6,4,7],[6,8,11],[6,8,13],[6,8,15],[6,8,17]],"52":[[13,8,6],[13,8,11],[13,8,15],[13,17,2],[13,17,6],[13,17,11],[13,17,15]],"53":[[12,10],[12,14]]};
const PAIR_DOMAIN=[[10,2],[10,4],[10,5],[10,6],[10,7],[14,10],[14,11],[14,12],[14,14],[14,15]];
function filterCyclicHorizon(M,rows,n,t){
 const memo=new Map();let calls=0,transitions=0;
 function go(k,s,q){calls++;if(k===0)return true;const key=k+"|"+s+"|"+q.join(",");if(memo.has(key))return memo.get(key);
  for(let c=0;c<2;c++){transitions++;const z=M.next(s,q,c);if(z&&M.headDomain((s+1)%240).includes(z[0])&&go(k-1,(s+1)%240,z)){memo.set(key,true);return true;}}
  memo.set(key,false);return false;
 }
 const outcomes=rows.map((q,i)=>({index:i,row:q,survives:go(n,t,q)}));
 const witnesses=outcomes.filter(x=>x.survives).map(x=>{let q=x.row,s=t,k=n;const trace=[{t:s,row:q}];while(k>0){let found=false;for(let c=0;c<2;c++){const z=M.next(s,q,c);if(z&&M.headDomain((s+1)%240).includes(z[0])&&go(k-1,(s+1)%240,z)){q=z;s=(s+1)%240;k--;trace.push({t:s,carry:c,row:q});found=true;break;}}if(!found)throw Error("missing witness");}return{index:x.index,trace};});
 return{horizon:n,start:t,outcomes,witnesses,calls,transitions,memo_entries:memo.size};
}
function reproduceLow(z){if(z!==1&&z!==2)throw Error("Expected1 or2");const M=makePrefixModel(),allowed=z===1?[9,10,11]:[3,5,7,11,12],choices=z===1?[8,9,17,18]:[1,3,5,9,10,12,14,18],core=[9,5,13,6,8,7,9,13,12,5,z+10],map=new Map(),scalar=[];for(const v of choices)for(let w=0;w<19;w++)for(let c=0;c<2;c++){const target=M.raw(20,[12,15,9,3,3,14,2,16,15,15,9,z,v,w],c).slice(1),retained=allowed.includes(target[11]);scalar.push({v,w,c,target,retained});if(retained)map.set(target.join(","),target);}const seeds=[...map.values()].sort((a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;}),deep=earlierLowCyclicTwelve(M,seeds,TERMINAL_DOMAINS,PAIR_DOMAIN,53),good=deep.survivingSeeds,ks=new Set(good.map(q=>q.join(","))),first=z5Forward(M,Array.from({length:11},(_,i)=>z+i).filter(w=>!allowed.includes(w)).map(w=>[...core,w]),{},[],36),second=earlierLowCyclicTwelve(M,seeds.filter(q=>!ks.has(q.join(","))),TERMINAL_DOMAINS,PAIR_DOMAIN,53),full=earlierLowCyclicTwelve(M,good.flatMap(q=>Array.from({length:19},(_,r)=>[...q,r])),TERMINAL_DOMAINS,PAIR_DOMAIN,53),late=filterCyclicHorizon(M,full.stages.at(-1).states,20,53);return{z,scalar,seeds,good,first,second,full,late};}
if(typeof module!=="undefined"){module.exports={reproduceLow};if(require.main===module)process.stdout.write(JSON.stringify(reproduceLow(Number(process.argv[2])))+"\n");}
