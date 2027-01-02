const fs=require('fs');
function experiment(table){
 const a=table.trim().split(/\s+/).map(Number),[p,b,m]=a,G=a.slice(3,3+p),F=Array.from({length:p},(_,i)=>a.slice(3+p+i*b,3+p+(i+1)*b)),W=Array.from({length:p},(_,i)=>a.slice(3+p+p*b+i*m,3+p+p*b+(i+1)*m));
 const rev=x=>x.slice().reverse(),eq=(x,y)=>x.length===y.length&&x.every((v,i)=>v===y[i]),rep=(x,n)=>Array.from({length:n},()=>x).flat(),assert=(x,s)=>{if(!x)throw Error(s)};
 const norm=(x,c=0)=>{let y=[];for(const v of x){let s=v+c;y.push(s%10);c=Math.floor(s/10)}return [y,c]};
 const pair=x=>x.map((v,i)=>v+x[x.length-1-i]);
 const A=F.map(x=>norm(x)[1]),L=W.map((x,t)=>norm(x,A[t])[0]),R=W.map(x=>norm(rev(x))[1]),M=F.map((x,t)=>G[t]?norm(rev(x),R[t])[0].slice(0,1):[]);
 const expand=(s,n)=>s.H.concat(rep(s.B,n),s.J,rep(rev(s.B),n),rev(s.H));
 const raw=(t,C)=>{let [d,h]=norm(C,A[t]),[e]=norm(rev(W[t]),h);return pair(L[t].concat(d,e,M[t]))};
 const template=(t,q,C)=>{let pre=F[t].concat(rep(W[t],q));return pre.concat(C,rev(pre))};
 const numeric=x=>x.reduceRight((v,d)=>10n*v+BigInt(d),0n);
 const canon=(t,H,B,J)=>{let d=0,k=0;H=H.slice();J=J.slice();while(H.length>=20&&eq(H.slice(0,20),W[t])){H=H.slice(20);k++}
 while(H.length>=B.length&&eq(H.slice(-B.length),B)){H=H.slice(0,-B.length);d++}
 while(J.length>=2*B.length&&eq(J.slice(0,B.length),B)&&eq(J.slice(-B.length),rev(B))){J=J.slice(B.length,-B.length);d++}
 return {t,H,B,J,d,k}};
 function step(s){
  let {t,H,B,J}=s,m=B.length,l=H.length+m+20;
  let r2=raw(t,expand(s,2)),r3=raw(t,expand(s,3));
  let h=r2.slice(0,l),j=r2.slice(l,-l),b=r3.slice(l,l+m);
  assert(j.length===2*m+J.length+G[t],"core length");
  let [u,c]=norm(H,A[t]),[a0,c1]=norm(B,c),[a1,c2]=norm(B,c1);
  assert(norm(B,c2)[1]===c2&&c1===c2,"left carry fixed");
  let [v,c3]=norm(J,c2),[d0,c4]=norm(rev(B),c3),[d1,c5]=norm(rev(B),c4);
  assert(c4===c5,"right carry fixed");
  let dr=rev(d1),formula=a1.map((x,i)=>x+dr[(i+m-G[t])%m]);
  assert(eq(formula,b),"bulk formula");
  assert(eq(r3,h.concat(b,j,rev(b),rev(h))),"symbolic n3");
  let z=canon((t+1)%8,h,b,j),delta=z.d-2,gain=z.k-1;
  assert(2*m*delta+2*(z.H.length-H.length)+z.J.length-J.length+40*gain===G[t],"width");
  return {...z,delta,gain};
 }
 let state=27010208;function rand(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return Math.floor(state/4294967296*n)}
 let checks=0,arith=0,carry=0,outer=0;
 for(let t=0;t<8;t++){let N=numeric(template(t,1,[0])),s=N.toString();assert(s[0]!==s.at(-1),"outer");outer++}
 for(let t=0;t<8;t++)for(let m=1;m<=12;m++)for(let trial=0;trial<10;trial++){
  let H=Array.from({length:rand(40)},()=>rand(19)),B=Array.from({length:m},()=>rand(19)),j=Array.from({length:rand(12)},()=>rand(19)),J=j.concat(trial%2?[rand(19)]:[],rev(j)),s={t,H,B,J},z=step(s);carry++;
  for(let n of [2,3,4,9,17]){
   let C=expand(s,n),actual=raw(t,C),q=4,cn=n+z.delta;assert(cn>=0,"exponent");
   let normalized=rep(W[z.t],z.k).concat(expand(z,cn),rep(rev(W[z.t]),z.k));
   assert(eq(actual,normalized),"raw replay");checks++;
   if(n===9){let N=numeric(template(t,q,C)),str=N.toString(),N1=N+BigInt(rev([...str]).join(""));assert(str[0]!==str.at(-1),"pal");assert(N1===numeric(template(z.t,q+z.gain,expand(z,cn))),"integer");arith++}
  }
 }
 let counts={},cycles=[],longest=0,best=null,tests=0,maxD=-Infinity,maxE=-Infinity,byPeriod={};
 function walk(s){
  const m=s.B.length;let seen=new Map(),D=0,E=0,minD=0,minE=0;
  for(let i=0;i<=240;i++){
   let key=JSON.stringify([s.t,s.H,s.B,s.J]);
   if(seen.has(key)){let [j,d,e]=seen.get(key),T=i-j,dd=D-d,ee=E-e;assert(2*m*dd+40*ee===T/2,"cycle mass");cycles.push({T,dd,ee,entry:j,s,minD,minE});return ["cycle",i]}
   seen.set(key,[i,D,E]);
   if(s.H.length+s.J.length>240)return ["cap",i];
   if(i===240)return ["limit",i];
   let z=step(s);D+=z.delta;E+=z.gain;minD=Math.min(minD,D);minE=Math.min(minE,E);maxD=Math.max(maxD,D);maxE=Math.max(maxE,E);s=z;
   if(i+1>=80){let score=s.H.length+s.J.length;if(!best||score<best.score)best={clock:i+1,score,D,E,t:s.t,H:s.H,B:s.B,J:s.J}}
  }
 }
 function test(s){let [why,n]=walk(s);counts[why]=(counts[why]||0)+1;longest=Math.max(longest,n);tests++;let p=byPeriod[s.B.length]??={seeds:0,longest:0};p.seeds++;p.longest=Math.max(p.longest,n)}
 for(let t=0;t<8;t++)for(let x=0;x<19;x++)for(let y=0;y<19;y++)if(x!==y)test({t,H:[],B:[x,y],J:[]});
 for(let i=0;i<2400;i++){let m=3+rand(10),h=rand(30),j=Array.from({length:rand(6)},()=>rand(19));test({t:rand(8),H:Array.from({length:h},()=>rand(19)),B:Array.from({length:m},()=>rand(19)),J:j.concat(i%2?[rand(19)]:[],rev(j))})}
 return {checks,arith,carry,outer,tests,counts,longest,maxD,maxE,byPeriod,best,cycles};
}
console.log(JSON.stringify(experiment(fs.readFileSync('calculation/decimal_frontier/period-eight-centres/stack-and-fixed-centre-returns/rec0.tbl','utf8')),null,2));
