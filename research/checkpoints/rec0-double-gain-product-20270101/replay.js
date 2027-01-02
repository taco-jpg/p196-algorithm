function replayAll(table,log){
 const a=table.trim().split(/\s+/).map(Number),[p,b,m]=a,G=a.slice(3,11),B=Array.from({length:p},(_,i)=>a.slice(11+i*b,11+(i+1)*b)),W=Array.from({length:p},(_,i)=>a.slice(11+p*b+i*m,11+p*b+(i+1)*m));
 const rev=x=>x.slice().reverse(),eq=(x,y)=>x.length===y.length&&x.every((v,i)=>v===y[i]),pair=x=>x.map((v,i)=>v+x[x.length-1-i]);
 function norm(x,c=0){let d=[];for(let v of x){let z=v+c;d.push(z%10);c=Math.floor(z/10)}return [d,c]}
 const A=B.map(x=>norm(x)[1]),L=W.map((x,t)=>norm(x,A[t])[0]),R=W.map(x=>norm(rev(x))[1]),M=B.map((x,t)=>G[t]?norm(rev(x),R[t])[0].slice(0,1):[]);
 function template(t,q,c){let v=B[t].concat(...Array.from({length:q},()=>W[t]));return v.concat(c,rev(v))}
 function value(x){let n=0n;for(let i=x.length-1;i>=0;i--)n=n*10n+BigInt(x[i]);return n}
 const rv=n=>BigInt(n.toString().split("").reverse().join(""));
 function advance(t,c){let [d,h]=norm(c,A[t]),[e,o]=norm(rev(W[t]),h);if(o!==R[t])throw Error("outlet");let j=(t+1)%8,u=pair(L[t].concat(d,e,M[t])),k=0;while(u.length>=40&&eq(u.slice(0,m),W[j])&&eq(u.slice(-m),rev(W[j]))){u=u.slice(m,-m);k++}return [j,u,k-1]}
 let checked=0,states=0,records=[],hist={},triples=0,maxGain=0,minimumReserve=Infinity,byPhase={};
 for(let r of log.samples){
   let phase=r.t,c=r.x,g=0,low=0,high=0,trace=[{phase,c,g}],times=[];
   for(let i=1;i<=162;i++){let dg;[phase,c,dg]=advance(phase,c);g+=dg;low=Math.min(low,g);high=Math.max(high,g);if(dg>0)times.push(i);trace.push({phase,c,g});}
   if(!eq(times,r.gainTimes)||high!==r.maximumCumulativeGain||g!==r.finalGain)throw Error("original log mismatch");
   if(times[0]!==1||times[1]!==2||trace[1].g!==1||trace[2].g!==2||!eq(trace[1].c,r.y)||!eq(trace[2].c,r.z))throw Error("product trace mismatch");
   let reserve=1-low,n=value(template(r.t,reserve,r.x)),seed=n.toString(),peakDigits=seed.length;
   for(let i=0;i<trace.length;i++){let s=trace[i],q=reserve+s.g;if(q<1)throw Error("reserve");minimumReserve=Math.min(minimumReserve,q);if(n<=0n||n===rv(n)||n!==value(template(s.phase,q,s.c)))throw Error("whole decimal mismatch");states++;peakDigits=Math.max(peakDigits,n.toString().length);if(i+1<trace.length){n+=rv(n);checked++;}}
   if(times.length===3)triples++;maxGain=Math.max(maxGain,high);hist[times.length]=(hist[times.length]||0)+1;byPhase[r.t]=(byPhase[r.t]||0)+1;
   records.push({phase:r.t,centre:r.x,intermediate:r.y,target:r.z,tag:r.tag,sourceCount:r.count,reserve,seed,positiveOrdinaryTimes:times,maximumCumulativeGain:high,finalGain:g,peakDigits});
 }
 return {checked,states,triples,maxGain,minimumReserve,hist,byPhase,records}
}
const fs=require('fs');console.log(JSON.stringify(replayAll(fs.readFileSync(process.argv[2]||"calculation/decimal_frontier/period-eight-centres/stack-and-fixed-centre-returns/rec0.tbl",'utf8'),JSON.parse(fs.readFileSync(process.argv[3]||"research/checkpoints/rec0-double-gain-product-20270101/run.json",'utf8'))),null,2));
