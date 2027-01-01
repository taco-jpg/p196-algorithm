function positiveEdges(table) {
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
 const reports=[];let checked=0,walked=0,cycle=null;
 for(let t=0;t<p;t++){const j=(t+1)%p, rows=[];for(let h=0;h<2;h++){
 const [e,out]=norm(W[t].slice().reverse(),h);
 if(out!==R[t])throw Error("right stable");
 const fixed=L[t].map((v,i)=>v+(G[t]?(i===0?M[t][0]:e[m-i]):e[m-1-i]));
 if(!eq(fixed,W[j])){rows.push({h,fixedOK:false,count:"0",canonical:"0"});continue}
 // l: left incoming, r: right outgoing, prev: preceding right digit,
 // diff: at least one source coefficient differs from W[t].
 let states=new Map();states.set(`${A[t]},${h},${e[0]},0`,{count:1n,prefix:[]});
 for(let i=0;i<m;i++){let ns=new Map();for(let [key,record] of states){let [l,r,prev,diff]=key.split(",").map(Number);
 for(let x=0;x<=18;x++)for(let ri=0;ri<2;ri++){let dl=(x+l)%10,dr=(x+ri)%10,lo=Math.floor((x+l)/10);if(Math.floor((x+ri)/10)!==r)continue;
 if(dl+(G[t]?prev:dr)!==W[j][i])continue;
 let k=`${lo},${ri},${dr},${Number(diff||x!==W[t][i])}`;let q=ns.get(k);
 if(q)q.count+=record.count;else ns.set(k,{count:record.count,prefix:record.prefix.concat([x])});
 }}states=ns}
 let total=0n,canonical=0n,examples=[];
 for(let [key,record] of states){let [l,r,prev,diff]=key.split(",").map(Number);total+=record.count;if(!diff)continue;canonical+=record.count;
 // An even coefficient 0 or 18 connects either pair of inward carries.
 const mid=r?18:0,c=record.prefix.concat(mid,record.prefix.slice().reverse());
 if(norm(c,A[t])[1]!==h)throw Error("actual carry");
 let [jj,u,dq]=advance(t,c);if(dq<1||eq(c.slice(0,m),W[t]))throw Error("not canonical positive edge");
 const before=template(t,2,c),after=template(jj,2+dq,u);
 if(!eq(step(before),after)||value(after)!==value(before)+rev(value(before)))throw Error("whole numeric edge");
 checked++;let gain=0,tt=t,v=c,seen=new Map(),maxGain=0,exit=0;
 for(let i=0;i<=400;i++){if(v.length>400){exit=i;break}let key2=tt+":"+v.join(",");if(seen.has(key2)){let [old,g]=seen.get(key2),T=i-old,e=gain-g;if(e<=0||T!==80*e)throw Error("unexpected cycle");let z=template(tt,T,v),n=value(z),seed=n.toString();for(let k=0;k<T;k++){if(n===rev(n))throw Error("palindrome");n+=rev(n);z=step(z);if(value(z)!==n)throw Error("numerical trajectory")}if(!eq(z,template(tt,T+e,v)))throw Error("failed return");cycle={seed,T,e,phase:tt,centre:v};break}seen.set(key2,[i,gain]);let d;[tt,v,d]=advance(tt,v);gain+=d;maxGain=Math.max(maxGain,gain);exit=i+1}walked++;
 examples.push({state:key,count:record.count.toString(),centre:c,target:u,stepGain:dq,walkExit:exit,walkMaxGain:maxGain,walkFinalGain:gain});
 }
 rows.push({h,fixedOK:true,count:total.toString(),canonical:canonical.toString(),states:states.size,examples});
 }reports.push({phase:t,growth:G[t],rows})}
 return {reports,checked,walked,cycle};
}
const fs=require('fs');console.log(JSON.stringify(positiveEdges(fs.readFileSync(process.argv[2]||'calculation/decimal_frontier/period-eight-centres/stack-and-fixed-centre-returns/rec0.tbl','utf8')),null,2));
