console.log(JSON.stringify((()=>{
const R=n=>BigInt([...String(n)].reverse().join('')),P=n=>10n**BigInt(n),rep=(x,n)=>Array(n).fill(x),out=[];
for(let [k,j,x]of[[3,1,1],[3,3,8],[5,2,4],[7,4,8],[11,3,2],[21,5,7]]){let h=(k-1)/2,r=2*k,t=3*h+1,m=2*t*j+k,X=P(k),Z=P(t),Q=P(r-1),Y=P(m),Rk=(X-1n)/9n,a=BigInt(x)*Rk,b=BigInt(9-x)*Rk,v=-5n*Rk,N=(10n*a*Q+v)*Y*Y/10n-(b*Q+a)*Y+b-v*Q;
let alt=(a*X*Z**BigInt(2*j)-b)*(Z**BigInt(2*j+2)-1n)+v*Q*(Z**BigInt(4*j)-1n);if(N!==alt||N%(Z*Z-1n))throw Error('factor');
let s=String(N),literal=String(x).repeat(k-1)+String(x-1)+'9'.repeat(k)+'4'.repeat(k)+'9'.repeat(m-3*k)+String(x).repeat(k)+'9'.repeat(k-1)+String(9-x).repeat(k-1)+String(10-x)+'0'.repeat(m-3*k+1)+'5'.repeat(k)+'0'.repeat(k-1)+String(9-x).repeat(k);
if(s!==literal||s.length!==2*(m+t)||N===R(N))throw Error('literal');
let q=[...s].map((d,i)=>+d+ +s[s.length-1-i]),left=[...rep(9,k-1),8,...rep(9,k-1),14,...rep(9,k-1),4,...rep(9,m-3*k),10,...rep(9,k-1),...rep(18,h)];if(JSON.stringify(q)!==JSON.stringify([...left,...left.slice().reverse()]))throw Error('raw');
let p=[];for(let i=0;i<q.length;i++)p.push(q[i]-(p[i-t]||0));if(p.slice(-t).some(d=>d!==0))throw Error('poly quotient');p=p.slice(0,-t);let debt=p.map((d,i)=>d<0||d>9?[i,d]:null).filter(Boolean),central=[10,...rep(9,h-1),5,...rep(0,h-1),5,...rep(9,h-1),10];if(JSON.stringify(debt)!==JSON.stringify([[m,10],[m+t-1,10]])||!p.every((d,i)=>d===p[p.length-1-i])||JSON.stringify(p.slice(m,m+t))!==JSON.stringify(central))throw Error('debt');
let C=p.reduce((z,d)=>10n*z+BigInt(d),0n),F=N+R(N);if(F!==(Z+1n)*C||F%(Z*Z-1n)||F===R(F)||String(F).length!==s.length||C===R(C))throw Error('actual');
out.push({k,j,x,r,t,m,width:s.length,debt,central,retainedMinusRank:2*t,retainedPlusRank:t,flat:true});}
return out;})(),null,2));
