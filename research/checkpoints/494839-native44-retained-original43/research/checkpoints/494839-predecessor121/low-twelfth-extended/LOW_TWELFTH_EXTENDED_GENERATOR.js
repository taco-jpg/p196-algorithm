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

function lowTwelfthExtended(M) {
 const all=[];
 for(let z=1;z<=7;z++){
  let states=Array.from({length:19},(_,v)=>[12,15,9,3,3,14,2,16,15,15,9,z,v]);
  const stages=[{phase:20,states}]; const counts=[];
  for(let t=20;t<53;t++){
   const map=new Map(),edges=[];let headReject=0,h27Reject=0,h36Reject=0;
   for(const src of states)for(let c=0;c<=1;c++){
    const dst=M.next(t,src,c);if(!dst)continue;
    if(!M.headDomain(t+1).includes(dst[0])){headReject++;continue;}
    if(t+1===27&&dst[6]===10){h27Reject++;continue;}
    if(t+1===36&&dst[4]!==15){h36Reject++;continue;}
    map.set(dst.join(","),dst);edges.push({src,c,dst});
   }
   states=[...map.values()].sort((a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;});
   counts.push({phase:t+1,states:states.length,edges:edges.length,headReject,h27Reject,h36Reject});
   stages.push({phase:t+1,states,edges});
   if(states.length>200000)throw Error("bounded diagnostic state cap");
  }
  all.push({z,counts,stages,phase36Profile:stages.find(x=>x.phase===36).states.map(q=>q.slice(0,9)),final53:states});
 }
 return all;
}
