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
function nineMinimalForward(M,seeds,domains,pairs,stop){
 const ds=Object.fromEntries(Object.entries(domains).map(([s,qs])=>[s,new Set(qs.map(q=>q.join(",")))])),ps=new Set(pairs.map(p=>p.join(",")));
 const cm=new Map();function cyclic(k,t,q){if(k===0)return true;const key=k+"|"+t+"|"+q.join(",");if(cm.has(key))return cm.get(key);for(let c=0;c<2;c++){const v=M.next(t,q,c);if(v&&M.headDomain((t+1)%240).includes(v[0])&&cyclic(k-1,(t+1)%240,v)){cm.set(key,true);return true;}}cm.set(key,false);return false;}
 let states=seeds;const stages=[{phase:21,states,edges:[]}],counts=[];
 for(let t=21;t<stop;t++){
  const n=t+1,map=new Map(),raw=[];let rejected=0;
  for(let i=0;i<states.length;i++)for(let c=0;c<2;c++){
   const q=M.next(t,states[i],c);if(!q)continue;
   let ok=(n!==22||q[10]===9)&&M.headDomain(n).includes(q[0])&&(n!==27||q[6]!==10)&&(n!==36||(q[4]===15&&q[5]===15&&q[6]===0))&&(n!==37||q.slice(0,6).join(",")==="12,11,4,7,12,6")&&(n!==45||q.slice(0,4).join(",")==="4,5,12,14");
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
function reducedZ9(){const M=makePrefixModel(),core=[9,5,13,6,8,7,9,13,12,5,9],short_scalar_cases=[],long_scalar_cases=[],map=new Map();for(let v=0;v<19;v++)for(let c=0;c<2;c++)short_scalar_cases.push({v,c,reverse_carry_at12:Math.floor((v+c)/10),target:M.raw(20,[12,15,9,3,3,14,2,16,15,15,9,9,v],c).slice(1)});for(const v of[1,3,5,7])for(let w=0;w<19;w++)for(let c=0;c<2;c++){const target=M.raw(20,[12,15,9,3,3,14,2,16,15,15,9,9,v,w],c).slice(1);long_scalar_cases.push({v,w,c,target});map.set(target.join(","),target);}const long_seeds=[...map.values()].sort((a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;}),first_cover=nineMinimalForward(M,Array.from({length:19},(_,w)=>w).filter(w=>![11,13,15,17].includes(w)).map(w=>[...core,w]),{},[],36),second_cover=nineMinimalForward(M,long_seeds,{},[],53),counts=[first_cover,second_cover].map(c=>({seeds:c.stages[0].states.length,rows:c.stages.reduce((n,s)=>n+s.states.length,0),edges:c.stages.reduce((n,s)=>n+s.edges.length,0),last_phase:c.stages.at(-1).phase,final_rows:c.stages.at(-1).states.length}));return{short_scalar_cases,long_scalar_cases,long_seeds,first_cover,second_cover,counts};}
if(typeof module!=="undefined"){module.exports={makePrefixModel,nineMinimalForward,reducedZ9};if(require.main===module)process.stdout.write(JSON.stringify(reducedZ9())+"\n");}
