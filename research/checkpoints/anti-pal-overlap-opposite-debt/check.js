// Selected exact literal controls only. No horizon or all-time inference.
const rev=n=>BigInt(String(n).split('').reverse().join('')),f=n=>n+rev(n),safe=n=>n>0n&&n!==rev(n);
const fold=n=>{let d=String(n).split('').map(Number),m=Math.floor(d.length/2);return [Array.from({length:m},(_,i)=>d[i]+d[d.length-1-i]),d.length%2?2*d[m]:null]};
const arr=(v,c)=>Array(c).fill(v),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(b,s)=>{if(!b)throw Error(s)};
let cases=0,clocks=0,safeRows=0;
for(const u of [3,4,5,6,7,10,15,24]){
 const r=2*u+2,R=10n**BigInt(r),A=BigInt('1'.repeat(u)+'0'.repeat(u+2)),N=(R-1n)*(R+A+1n),Q=BigInt('1'.repeat(u)+'09'+'8'.repeat(u)+'9'+'8'.repeat(u)+'90'+'1'.repeat(u));
 let n=N;const step=(g)=>{check(safe(n),'unsafe');safeRows++;let L=String(n).length;n=f(n);check(String(n).length===L+g,'clock');clocks++};
 check(String(N).length===4*u+5&&N%(10n*R-1n)!==0n&&eq(fold(N),[[...arr(10,u),9,18,...arr(17,u)],18]),'source');
 step(1);step(0);check(n===11n*Q&&n%(10n*R-1n)===0n,'Q');
 const E=[[2,...arr(4,u-1),3,9,15,...arr(14,u-1),16],[4,...arr(8,u-1),7,9,11,...arr(10,u-1),14],[8,...arr(16,u-1),15,9,3,...arr(2,u-1),10],[17,13,...arr(14,u-2),11,9,7,...arr(4,u-2),5,1]];
 for(let i=0;i<4;i++){check(eq(fold(n),[E[i],null]),'phase '+i);step(i===3?1:0)}step(0);
 const h=[8,4,...arr(5,u-2),2,9,7,...arr(4,u-2),5,1],h0=h.map(x=>x===9?0:x);
 check(n===11n*BigInt(h0.join('')+h.slice().reverse().join(''))&&String(n).length===4*u+7&&safe(n)&&fold(n)[1]===4,'P8');safeRows++;
 let t=u+1,Qold=BigInt('1'.repeat(t)+'8'.repeat(t)+'9'+'8'.repeat(t)+'1'.repeat(t)),nold=11n*Qold;
 check(11n*Q-nold===-99n*10n**BigInt(u)*(10n*R-1n),'difference');
 for(let i=0;i<5;i++)nold=f(nold);
 const hOld=[8,4,...arr(5,u-3),6,6,0,3,3,...arr(4,u-3),5,1],hOld9=hOld.map(x=>x===0?9:x);
 check(nold===11n*BigInt(hOld9.join('')+hOld.slice().reverse().join(''))&&f(nold)!==f(n),'old contrast');
 if(u>=5){let pre=[17,5,0,...arr(2,u-4)],post=[...arr(16,u-4),18,12];check(eq(fold(n),[[...pre,1,15,3,15,3,17,...post],4])&&eq(fold(nold),[[...pre,4,6,13,5,12,14,...post],4]),'packets')}
 cases++;
}
console.log(JSON.stringify({status:'PASS',cases,clocks,safeRows}));