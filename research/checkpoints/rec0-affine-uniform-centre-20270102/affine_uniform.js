const fs=require('fs');
function run(table){
 const a=table.trim().split(/\s+/).map(Number),[p,b,m]=a,G=a.slice(3,3+p), B=Array.from({length:p},(_,i)=>a.slice(3+p+i*b,3+p+(i+1)*b)),W=Array.from({length:p},(_,i)=>a.slice(3+p+p*b+i*m,3+p+p*b+(i+1)*m));
 const rev=x=>x.slice().reverse(), eq=(x,y)=>x.length===y.length&&x.every((v,i)=>v===y[i]);
 const norm=(x,c=0)=>{let y=[];for(const v of x){let s=v+c;y.push(s%10);c=Math.floor(s/10)}return [y,c]};
 const pair=x=>x.map((v,i)=>v+x[x.length-1-i]);
 const A=B.map(x=>norm(x)[1]),L=W.map((x,t)=>norm(x,A[t])[0]),R=W.map(x=>norm(rev(x))[1]),M=B.map((x,t)=>G[t]?norm(rev(x),R[t])[0].slice(0,1):[]);
 const template=(t,q,C)=>{let pre=B[t].concat(...Array.from({length:q},()=>W[t]));return pre.concat(C,rev(pre))};
 const expand=(H,c,n)=>H.concat(Array(n).fill(c),rev(H));
 const numeric=x=>x.reduceRight((v,d)=>10n*v+BigInt(d),0n);
 const assert=(x,s)=>{if(!x)throw Error(s)};
 function ordinary(t,C){let [d,h]=norm(C,A[t]),[e]=norm(rev(W[t]),h),u=pair(L[t].concat(d,e,M[t])),j=(t+1)%8,k=0;while(u.length>=40&&eq(u.slice(0,20),W[j])){u=u.slice(20,-20);k++}return [j,u,k-1]}
 function canon(t,H,c){H=H.slice();let delta=0,k=0;while(H.length&&H.at(-1)===c){H.pop();delta+=2}while(eq(Array.from({length:20},(_,i)=>i<H.length?H[i]:c),W[t])){if(H.length<20){delta-=2*(20-H.length);H=[]}else H=H.slice(20);k++}return {H,c,delta,k}}
 function symbolic(t,H,c){
   let [u,h]=norm(H,A[t]);let [[x],h1]=norm([c],h);let [[y],h2]=norm([c],h1);assert(h1===h2,"carry not stationary");
   let [v,h3]=norm(rev(H),h2),[w]=norm(rev(W[t]),h3);
   let U=L[t].concat(u,[x]),V=v.concat(w,M[t]),rv=rev(V);
   assert(U.length===V.length+1-G[t],"length");
   let cap=rv.map((z,i)=>z+U[i]),delta=-1;
   if(!G[t]){cap.push(U.at(-1)+y);delta--}
   let j=(t+1)%8, z=canon(j,cap,2*y);
   return {t:j,H:z.H,c:z.c,delta:delta+z.delta,gain:z.k-1}
 }
 let state=30270102;function rnd(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n}
 let checks=0,full=0,counts={},longest=0,closest=null,cycles=[],maxGain=-Infinity,maxDelta=-Infinity;
 for(let t=0;t<8;t++)for(let c=0;c<=18;c++)for(let h=0;h<6;h++){
   let raw=Array.from({length:h*7},()=>rnd(19)),v=canon(t,raw,c);
   for(let n of [82,83,160]){
    let H=v.H,C=expand(H,c,n),s=symbolic(t,H,c),[j,Z,g]=ordinary(t,C);
    assert(j===s.t&&g===s.gain&&eq(Z,expand(s.H,s.c,n+s.delta)),"symbolic mismatch");checks++;
    if(n===82){let q=4,N=numeric(template(t,q,C)),str=N.toString();assert(str!==[...str].reverse().join(""),"pal");let N1=N+BigInt([...str].reverse().join(""));assert(N1===numeric(template(j,q+g,Z)),"integer mismatch");full++}
   }
 }
 function walk(t,H,c,limit=360){
  let v=canon(t,H,c);H=v.H;let d=0,g=0,seen=new Map(),minD=0,minG=0;
  for(let i=0;i<=limit;i++){
    let key=[t,c,H.join(",")].join(";");
    if(seen.has(key)){let [k,od,og]=seen.get(key),T=i-k,dd=d-od,gg=g-og;assert(40*gg+dd===T/2,"mass");let cyc={T,dd,gg,t,H,c,entry:k,minD,minG};cycles.push(cyc);return ["cycle",i]}
    seen.set(key,[i,d,g]);
    if(H.length>220)return ["cap",i];
    if(i===limit)return ["limit",i];
    let z=symbolic(t,H,c);t=z.t;H=z.H;c=z.c;d+=z.delta;g+=z.gain;minD=Math.min(minD,d);minG=Math.min(minG,g);maxGain=Math.max(maxGain,g);maxDelta=Math.max(maxDelta,d);
    if(i+1>=80&&g>=0&&(!closest||H.length<closest.capLength))closest={clock:i+1,capLength:H.length,g,d,t,c,H};
  }
 }
 let seeds=0;function test(t,H,c){let [why,k]=walk(t,H,c);counts[why]=(counts[why]||0)+1;longest=Math.max(longest,k);seeds++}
 for(let t=0;t<8;t++)for(let c=0;c<=18;c++){test(t,[],c);for(let h=0;h<=18;h++)if(h!==c)test(t,[h],c)}
 for(let i=0;i<6000;i++){let t=rnd(8),c=rnd(19),len=rnd(70);test(t,Array.from({length:len},()=>rnd(19)),c)}
 return {checks,full,seeds,counts,longest,maxGain,maxDelta,closest,cycles};
}
console.log(JSON.stringify(run(fs.readFileSync("calculation/decimal_frontier/period-eight-centres/stack-and-fixed-centre-returns/rec0.tbl",'utf8')),null,2));
