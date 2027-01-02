// Exact physical regression for the all-calendar Run27 cross-stock transport lemma.
// Not a seed search, not an all-time existence certificate.
"use strict";
const P=[[10,4,0],[0,4,0],[4,10,0],[3,1,0],[3,11,0],[3,10,1],[4,10,0]];
const U=[[4,9,1],[4,10,0],[4,0,0],[4,10,0]];
const V=[[4,9,1],[4,10,0],[3,1,0],[10,4,0],[9,4,1],[11,3,0],[10,3,1],[10,4,0],[9,4,1],[10,4,0],[10,3,1],[10,4,0],[10,3,1]];
function ck(x,m){if(!x)throw Error(m);}
function eq(x,y){return x.length===y.length&&x.every((v,i)=>v===y[i]);}
function word(k){
 const path=P.concat(Array.from({length:k},()=>U).flat(),V);
 const h=path.length,s=2*h+4,u=s+1,L=3*s-2;
 const a=path.map(x=>x[0]).concat([7],path.map(x=>x[1]).reverse());
 const p=a.concat([4,14,4],a.slice().reverse()),q=Array(L).fill(0);
 for(let i=0;i<p.length;i++){q[i]+=p[i];q[i+u]+=p[i];}
 ck(L===130+24*k&&q[0]===10&&q.every(x=>x>=0&&x<=18)&&eq(q,q.slice().reverse()),"admissible");
 return q;
}
function val(d){return BigInt(d.slice().reverse().join(""));}
function digits(n){return [...String(n)].reverse().map(Number);}
function raw(n){let d=digits(n);return d.map((v,i)=>v+d[d.length-1-i]);}
function rev(n){return BigInt([...String(n)].reverse().join(""));}
function realize(q){
 const d=Array(q.length).fill(0);
 for(let i=0;i<q.length/2;i++){d[i]=Math.min(9,q[i]);d[d.length-1-i]=q[i]-d[i];}
 const n=val(d);ck(eq(raw(n),q)&&String(n).length===q.length&&n!==rev(n),"true seed");
 return n;
}
function norm(q){
 let c=0,d=[],cs=[];
 for(const v of q){const w=v+c;d.push(w%10);c=Math.floor(w/10);cs.push(c);}
 const g=c;if(g)d.push(g);
 return {g,d,cs,q:d.map((v,i)=>v+d[d.length-1-i])};
}
function phase(x){return 2*x-(x>=10?18:0);}
function lowPot(x){return x===1?4:x===2?3:x<=5?2:x<=10?1:0;}
function stock(q,a,b,p){ck(a<b&&b<=q.length,"nonempty actual interval");for(let i=a;i<b;i++)ck(q[i]===p((i-a)),"stock "+i);}
function run(k){
 let q=word(k),n=realize(q),f=0,t=0,fluxCells=0,x=4,y=null,z=null;
 const A=[7,34+4*k,52+8*k],B=A.map(a=>a+4*k);
 stock(q,A[0],B[0],()=>4);
 stock(q,A[1],B[1],i=>[10,0,10,9][i%4]);
 stock(q,A[2],B[2],i=>[14,4,14,13][i%4]);
 ck(q[B[1]]===10,"last 9 anchored by actual following 10");
 while(t+f<4*k){
  ck(eq(raw(n),q)&&n!==rev(n)&&q.length===130+24*k+t-f,"actual current row");
  if(t>=1){
   const lo=A.map(a=>a+t),hi=B.map(b=>b-f);
   stock(q,lo[0],hi[0],()=>x);stock(q,lo[1],hi[1],()=>y);
   const nz=q[lo[2]];ck([0,9,18].includes(nz),"neutral");
   stock(q,lo[2],hi[2],()=>nz);
   if(z!==null&&z!==9)ck(z===nz,"absorbing neutral");
   z=nz;
   if(t===2)ck(q[0]===2&&q[1]===2,"head prefix");
   if(t===3)ck(q[0]===4,"head prefix");
   if(t===1)ck(q[21+4*k]===10&&q[0]===1&&x===8&&y===1,"first F safety");
   else ck(x+y===18&&x%2===0&&x>0&&x<18&&y>0&&y<18,"complement safety");
  }
  const m=n+rev(n),r=norm(q);
  const gam=i=>i===-1?0:r.cs[i],bet=i=>i===q.length?0:r.cs[q.length-1-i];
  const J=i=>r.g?q[i]+gam(i)-bet(i):gam(i)-bet(i+1);
  for(let i=1;i<q.length;i++){
   const mass=gam(i)+bet(r.g?i-1:i);
   ck(r.q[i]-2*q[i]+9*mass===J(i-1)-J(i),"actual signed interface flux");
   fluxCells++;
  }
  ck(m===val(r.d)&&eq(raw(m),r.q)&&m!==rev(m),"actual safe successor");
  ck(lowPot(r.q[0])+1<=lowPot(q[0])+4*r.g,"physical width potential");
  if(t===0){ck(r.g===1,"first G");x=8;y=1;}
  else {if(t===1)ck(r.g===0,"second F");x=phase(x);y=phase(y);}
  f+=1-r.g;t++;n=m;q=r.q;
 }
 const lower=Math.max(2*k,Math.floor((16*k-2)/7))+1;
 ck(t>=lower,"analytic safe horizon");
 return {k,initialWidth:130+24*k,safeSuccessors:t,guaranteed:lower,flats:f,growths:t-f,fluxCells};
}
const reports=[1,4,64].map(run);
if(typeof console!=="undefined")console.log(JSON.stringify(reports));
