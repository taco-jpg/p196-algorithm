// Exact integer regression only. No claim of kernel proof or all-time closure.
function run(){
 const rev=n=>BigInt(String(n).split('').reverse().join('')), step=n=>n+rev(n), pow=e=>10n**BigInt(e);
 const raw=n=>{let d=String(n).split('').reverse().map(Number);return d.map((x,i)=>x+d[d.length-1-i])};
 const assert=(v,m)=>{if(!v)throw Error(m)};
 let state=12345;const rnd=n=>(state=(Math.imul(state,1664525)+1013904223)>>>0)%n;
 let samples=0,clocks=0,pals=0,folds=0;
 for(let m=9;m<=99;m+=2)for(let a=4;a<=(m+1)/2;a++)for(let trial=0;trial<5;trial++){
  const b=m+4-a,L=4*m+8,w=L+1,B=Array(m+5).fill(0);B[a]=-(1+rnd(9));B[b]=-B[a];let last=a;
  for(let j=a+3;2*j<=m+1;j++)if(j-last>=3&&rnd(2)){B[j]=(1+rnd(9))*(rnd(2)?1:-1);B[m+4-j]=-B[j];last=j;}
  const P=(pow(m)-1n)*(pow(m+1)-1n)*(pow(m+2)-1n)*B.reduce((s,v,i)=>s+BigInt(v)*pow(i),0n);
  let n=pow(L)-1n+P,q=raw(n);
  assert(String(n).length===w,'width');
  assert(String(n).split('').map(Number).reduce((s,x)=>s+x,0)===9*(2*m+2+a),'mass');
  assert(q[0]===10&&q[b+1]===18-B[b],'outer/marker');
  let lo=2*m+8-a,hi=2*m+a;
  assert(q.slice(lo,hi+1).every(x=>x===0),'zero core');
  assert(String(step(n))[0]==='1'&&step(n)%10n===0n&&String(step(n)).length===w+1,'unique width target');
  if(a%2===0){
   const e=m+1+a/2,j=m+1;
   const Q=q.filter((_,i)=>i%e===j).reduce((s,v)=>s+v,0);
   assert(Q<=35&&q[j+e]===0&&q[j+2*e]===18-B[b],'rank four fold');folds++;
  }
  let K=2*a-7;
  while(K>0){
   q=raw(n); const W=q.length;
   const left=(W-K)/2;assert(Number.isInteger(left)&&q.slice(left,left+K).every(x=>x===0),'protected core');
   if(n===rev(n))pals++;
   let y=step(n),g=String(y).length-W;
   if(K>=3||(K===2&&g===1)){let d=String(y);let c=Math.floor(d.length/2);assert(d[c]==='0'&&d[Math.floor((d.length-1)/2)]==='0','central output');}
   K=Math.max(0,K-(g?1:2));n=y;clocks++;
  }
  samples++;
 }
 return {samples,clocks,pals,folds};
}
console.log(run());
