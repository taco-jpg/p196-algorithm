function ninePrefixStep(xs){
 if(!xs.length||xs[0]===0||xs.some(x=>x<0||x>18))return null;
 const lows=[0];for(const q of xs)lows.push(Math.floor((q+lows.at(-1))/10));
 const highs=Array(xs.length+1);highs[xs.length]=1-lows.at(-1);
 for(let i=xs.length-1;i>=0;i--)highs[i]=Math.floor((xs[i]+highs[i+1])/10);
 const overflow=highs[0];if(overflow>1)return null;
 let delay=overflow===0?-1:1;const out=[];
 for(let i=0;i<xs.length;i++){out.push(overflow===0?(xs[i]+lows[i])%10+(xs[i]+highs[i+1])%10:(xs[i]+lows[i])%10+delay);delay=overflow===0?-1:(xs[i]+highs[i+1])%10;}
 if(overflow===1&&delay!==9*lows.at(-1))return null;
 return{out,overflow,low:lows.at(-1),high:highs.at(-1),delay,lows,highs};
}

function prefixRanks(n){
 const N=19**n,rank=new Int32Array(N),cycles=[];let maxRank=0,maxStart=0,edges=0;
 const decode=x=>{const a=[];for(let i=0;i<n;i++){a.push(x%19);x=Math.floor(x/19);}return a;};
 const encode=a=>a.reduceRight((r,x)=>r*19+x,0);
 for(let root=0;root<N;root++){if(rank[root])continue;const path=[],seen=new Map();let k=root;
 while(k>=0&&!rank[k]&&!seen.has(k)){seen.set(k,path.length);path.push(k);const s=ninePrefixStep(decode(k));if(!s){k=-1;break;}edges++;k=encode(s.out);}
 if(k>=0&&seen.has(k)){cycles.push(path.slice(seen.get(k)).map(decode));for(const x of path)rank[x]=-1;}
 else {let h=k<0?0:rank[k];for(let i=path.length-1;i>=0;i--){if(h>=0)h++;rank[path[i]]=h;if(h>maxRank){maxRank=h;maxStart=path[i];}}}
 }
 const example=[];let x=decode(maxStart);for(let i=0;i<maxRank;i++){const s=ninePrefixStep(x);example.push({left:x,overflow:s?.overflow,low:s?.low});if(!s)break;x=s.out;}
 return{n,states:N,valid_edges:edges,cycles,maxRank,maxStart,example};
}