function research(table) {
 const a=table.trim().split(/\s+/).map(Number), [p,b,m]=a,G=a.slice(3,11);
 const B=Array.from({length:p},(_,i)=>a.slice(11+i*b,11+(i+1)*b)), W=Array.from({length:p},(_,i)=>a.slice(11+p*b+i*m,11+p*b+(i+1)*m));
 function norm(x,c=0){const y=[];for(const v of x){const z=v+c;y.push(z%10);c=z>=10?1:0;}return [y,c]}
 function pair(x){return x.map((v,i)=>v+x[x.length-1-i])}
 function template(t,q,c){const x=B[t].concat(...Array.from({length:q},()=>W[t]));return x.concat(c,x.slice().reverse())}
 function step(x){const [d,c]=norm(x);if(c)d.push(c);else while(d.length&&d[d.length-1]===0)d.pop();return pair(d)}
 const A=B.map(x=>norm(x)[1]), L=W.map((x,t)=>norm(x,A[t])[0]),R=W.map(x=>norm(x.slice().reverse())[1]),M=B.map((x,t)=>G[t]?norm(x.slice().reverse(),R[t])[0].slice(0,1):[]);
 function strip(t,u){let lo=0,hi=u.length,k=0;outer:while(hi-lo>=2*m){for(let j=0;j<m;j++)if(u[lo+j]!==W[t][j]||u[hi-1-j]!==W[t][j])break outer;lo+=m;hi-=m;k++}return [u.slice(lo,hi),k]}
 function advance(t,c){const [d,h]=norm(c,A[t]),[e]=norm(W[t].slice().reverse(),h),j=(t+1)%p;const [u,k]=strip(j,pair(L[t].concat(d,e,M[t])));return [j,u,k-1]}
 let state=0x70619601;function rng(n){state^=state<<13;state^=state>>>17;state^=state<<5;return (state>>>0)%n}
 const eq=(x,y)=>x.length===y.length&&x.every((v,i)=>v===y[i]);const make=(h,mid)=>h.concat(mid<0?[]:[mid],h.slice().reverse());
 function value(x){let n=0n;for(let i=x.length-1;i>=0;i--)n=n*10n+BigInt(x[i]);return n}
 function rev(n){return BigInt(n.toString().split("").reverse().join(""))}
 let controls=0;
 for(let t=0;t<p;t++)for(let h=0;h<30;h++)for(let q of [1,2,4]){const x=make(Array.from({length:h},()=>rng(19)),rng(2)?2*rng(10):-1);const [j,u,dq]=advance(t,x),z=template(t,q,x),zz=template(j,q+dq,u);if(!eq(step(z),zz)||value(zz)!==value(z)+rev(value(z)))throw Error("control");controls++}
 function edit(x,y){let prev=new Int16Array(y.length+1),cur=new Int16Array(y.length+1);for(let j=0;j<=y.length;j++)prev[j]=j;for(let i=1;i<=x.length;i++){cur[0]=i;for(let j=1;j<=y.length;j++)cur[j]=Math.min(prev[j]+1,cur[j-1]+1,prev[j-1]+(x[i-1]===y[j-1]?0:1));[prev,cur]=[cur,prev]}return prev[y.length]}
 function evaluate(c,T){let u=c,t=0,gain=0;for(let i=0;i<T;i++){let dq;[t,u,dq]=advance(t,u);gain+=dq;}const h=c.slice(0,Math.ceil(c.length/2)),v=u.slice(0,Math.ceil(u.length/2));const e=edit(h,v);if((u.length-c.length)!==T/2-40*gain)throw Error("length invariant");return {u,gain,e,score:3*Math.abs(T/80-gain)+e}}
 function verify(c,T,gain){let n=value(template(0,T,c));const seed=n.toString();let z=template(0,T,c);for(let i=0;i<T;i++){if(n===rev(n))throw Error("palindrome");n+=rev(n);z=step(z);if(value(z)!==n)throw Error("whole word mismatch");}if(!eq(z,template(0,T+gain,c)))throw Error("not a return");return {seed,period:T,gain,centre:c}}
 const results=[];let witness=null;
 for(const T of [80,160])for(const start of [16,32,64,96]){let best=null, trials=0, minGain=Infinity,maxGain=-Infinity;for(let restart=0;restart<5;restart++){
 let h=Array.from({length:start},()=>rng(19)),mid=-1,c=make(h,mid),z=evaluate(c,T);
 for(let i=0;i<120;i++){const hh=h.slice();let mm=mid;const type=rng(10),j=rng(hh.length+1);
 if(type<5&&hh.length)hh[rng(hh.length)]=rng(19);
 else if(type===5&&hh.length>8)hh.splice(Math.min(j,hh.length-1),1);
 else if(type===6&&hh.length<140)hh.splice(j,0,rng(19));
 else if(type===7)mm=mm<0?2*rng(10):-1;
 else if(type===8){const v=z.u.slice(0,Math.floor(z.u.length/2));const k=1+rng(6);for(let l=j;l<Math.min(j+k,hh.length,v.length);l++)hh[l]=v[l]}
 else if(hh.length>1){const k=rng(hh.length);hh[k]=18-hh[k]}
 const cc=make(hh,mm),zz=evaluate(cc,T);trials++;minGain=Math.min(minGain,zz.gain);maxGain=Math.max(maxGain,zz.gain);
 if(best===null||zz.score<best.score)best={score:zz.score,edit:zz.e,gain:zz.gain,length:cc.length,outLength:zz.u.length,centre:cc,output:zz.u};
 if(zz.gain===T/80&&eq(cc,zz.u)){witness=verify(cc,T,zz.gain);break}
 const temp=1+Math.floor((120-i)/30);if(zz.score<=z.score||rng(1000)<Math.floor(1000*Math.exp((z.score-zz.score)/temp))){h=hh;mid=mm;c=cc;z=zz}
 }if(witness)break
 }results.push({T,startHalf:start,trials,minGain,maxGain,best});if(witness)break}
 return {tableShape:[p,b,m],controls,results,witness};
}
const fs = require('fs');
console.log(JSON.stringify(research(fs.readFileSync(process.argv[2] || 'calculation/decimal_frontier/period-eight-centres/stack-and-fixed-centre-returns/rec0.tbl','utf8')),null,2));
