function shortCore(table) {
 const a=table.trim().split(/\s+/).map(Number),[p,b,m]=a,G=a.slice(3,11);
 const B=Array.from({length:p},(_,i)=>a.slice(11+i*b,11+(i+1)*b)),W=Array.from({length:p},(_,i)=>a.slice(11+p*b+i*m,11+p*b+(i+1)*m));
 function norm(x,c=0){let d=[];for(let v of x){let z=v+c;d.push(z%10);c=Math.floor(z/10)}return [d,c]}
 const pair=x=>x.map((v,i)=>v+x[x.length-1-i]),eq=(x,y)=>x.length===y.length&&x.every((v,i)=>v===y[i]);
 const A=B.map(x=>norm(x)[1]),L=W.map((x,t)=>norm(x,A[t])[0]),R=W.map(x=>norm(x.slice().reverse())[1]),M=B.map((x,t)=>G[t]?norm(x.slice().reverse(),R[t])[0].slice(0,1):[]);
 const template=(t,q,c)=>{let v=B[t].concat(...Array.from({length:q},()=>W[t]));return v.concat(c,v.slice().reverse())};
 function value(x){let n=0n;for(let i=x.length-1;i>=0;i--)n=n*10n+BigInt(x[i]);return n}
 const rev=n=>BigInt(n.toString().split("").reverse().join(""));
 function step(x){let [d,h]=norm(x);if(h)d.push(h);else while(d.length&&d[d.length-1]===0)d.pop();return pair(d)}
 function advance(t,c){let [d,h]=norm(c,A[t]),[e]=norm(W[t].slice().reverse(),h),j=(t+1)%p,u=pair(L[t].concat(d,e,M[t])),k=0;while(u.length>=40&&eq(u.slice(0,m),W[j])&&eq(u.slice(-m),W[j].slice().reverse())){u=u.slice(m,-m);k++}return [j,u,k-1]}
 function* cores(n){if(n===0){yield [];return}if(n===1){for(let x=0;x<=18;x+=2)yield [x];return}for(let inner of cores(n-2))for(let x=0;x<=18;x++)yield [x,...inner,x]}
 const interiors=Array.from({length:6},(_,i)=>Array.from(cores(i)));
 let targets=new Map(), rows=[], checks=0;
 for(let t=0;t<p;t++){const j=(t+1)%p;let totals=Array.from({length:6},()=>0n),uniq=Array.from({length:6},()=>new Set());
 for(let h=0;h<2;h++){const [e,out]=norm(W[t].slice().reverse(),h);
 if(out!==R[t])throw Error("right outlet");
 if(!eq(L[t].map((v,i)=>v+(G[t]?(i===0?M[t][0]:e[m-i]):e[m-1-i])),W[j]))continue;
 let states=new Map([[`${A[t]},${h},${e[0]},0`,{count:1n,prefix:[]}]]);
 for(let i=0;i<m;i++){let ns=new Map();for(let [key,rec] of states){let [l,r,prev,diff]=key.split(",").map(Number);
 for(let x=0;x<=18;x++)for(let ri=0;ri<2;ri++){let dl=(x+l)%10,dr=(x+ri)%10,lo=Math.floor((x+l)/10);if(Math.floor((x+ri)/10)!==r||dl+(G[t]?prev:dr)!==W[j][i])continue;
 let k=`${lo},${ri},${dr},${Number(diff||x!==W[t][i])}`,q=ns.get(k);if(q)q.count+=rec.count;else ns.set(k,{count:rec.count,prefix:rec.prefix.concat(x)});
 }}states=ns}
 for(let [key,rec] of states){let [l,r,prev,diff]=key.split(",").map(Number);if(!diff)continue;
 for(let s=0;s<6;s++)for(let inner of interiors[s]){let [d,o]=norm(inner,l);if(o!==r)continue;
 let c=rec.prefix.concat(inner,rec.prefix.slice().reverse()),u=pair(G[t]?d.concat(prev):d);
 let [jj,uu,gain]=advance(t,c);if(jj!==j||gain!==1||!eq(uu,u)||norm(c,A[t])[1]!==h)throw Error("physical centre mismatch");
 totals[s]+=rec.count;let k=j+":"+u.join(",");uniq[s].add(k);
 if(!targets.has(k)){let before=template(t,2,c),after=template(j,3,u);if(!eq(step(before),after)||value(after)!==value(before)+rev(value(before)))throw Error("ordinary check");checks++;targets.set(k,{phase:j,centre:u,sourcePhase:t,source:c});}
 }}
 }rows.push({phase:t,sourceWidths:[40,41,42,43,44,45],sourceCounts:totals.map(String),distinctTargets:uniq.map(x=>x.size)});
 }
 let follow=[], cycle=null, second=0, hist={}, best=null, max=0;
 for(let z of targets.values()){let t=z.phase,c=z.centre,g=1,high=1,first=null,seen=new Map(),exit=0;
 for(let i=0;i<=80;i++){let key=t+":"+c.join(",");if(seen.has(key)){let [k,old]=seen.get(key),T=i-k,e=g-old;if(T!==80*e||e<=0)throw Error("cycle accounting");let seed=template(t,T,c),raw=seed,n=value(raw),start=n.toString();for(let j=0;j<T;j++){if(n===rev(n))throw Error("palindrome");n+=rev(n);raw=step(raw);if(value(raw)!==n)throw Error("cycle arithmetic")}if(!eq(raw,template(t,T+e,c)))throw Error("cycle return");cycle={T,e,phase:t,centre:c,seed:start};break}
 seen.set(key,[i,g]);if(i===80)break;let dg;[t,c,dg]=advance(t,c);g+=dg;high=Math.max(high,g);if(dg>0&&first===null)first=i+1;exit=i+1;
 }if(first!==null){second++;hist[first]=(hist[first]||0)+1}
 if(best===null||g>best.gain)best={...z,gain:g,maxGain:high,firstSecond:first,finalPhase:t,finalCentre:c};max=Math.max(max,high);follow.push({phase:z.phase,centre:z.centre,sourcePhase:z.sourcePhase,source:z.source,gain:g,high,firstSecond:first,steps:exit});
 }
 return {rows,uniqueTargets:targets.size,ordinaryChecks:checks,secondPositive:second,secondPositiveHistogram:hist,maxGain:max,best,cycle,follow};
}
const fs=require('fs');console.log(JSON.stringify(shortCore(fs.readFileSync(process.argv[2]||'calculation/decimal_frontier/period-eight-centres/stack-and-fixed-centre-returns/rec0.tbl','utf8')),null,2));
