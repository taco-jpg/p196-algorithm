// Deterministic synthetic individual-edge controls, not closed-cap witnesses.
const P = require("./ports.json");
function N(a,c){let d=[];for(let x of a){d.push((x+c)%10);c=Math.floor((x+c)/10);}return {d,c};}
const mod=(x,n)=>(x%n+n)%n,alt=a=>a.reduce((s,x,i)=>s+(i%2?-x:x),0);
let tested=0,counts={};const failures=[];
for(let w=1;w<=6;w++){let count=0;for(let t=0;t<240;t++){const p=P[t];for(let k=0;k<500;k++){
const a=Array.from({length:w},(_,i)=>(k*37+t*17+i*13+Math.floor(k/(i+1))*11)%19);
const lo=N(a,p.L),hi=N([...a].reverse(),p.c);if(lo.c!==p.c||hi.c!==p.H)continue;
const high=hi.d.reverse(),raw=a.map((_,i)=>lo.d[i]+(p.g?(i?high[i-1]:p.p):high[i]));
raw.push(p.d+(p.g?high[w-1]:p.d));if(p.m?raw[0]!==p.target:raw[w]!==p.snext)continue;
const dst=p.m?raw.slice(1):raw.slice(0,w),sig=w%2?-1:1;
const mass=2*a.reduce((s,x)=>s+x,0)+p.L-p.H+(p.g?p.p+p.d-(p.m?p.target:p.snext):0);
const R=p.L-p.H+p.p+sig*p.d,cha=p.g?(p.m?p.target-R:R-sig*p.snext):2*alt(a)+p.L+p.H-2*sig*p.c;
if(mod(mass,9)!==mod(dst.reduce((s,x)=>s+x,0),9)||mod(cha,11)!==mod(alt(dst),11))failures.push({w,t,a,dst,mass,cha});
tested++;count++;}}counts[w]=count;}
console.log(JSON.stringify({tested,counts,failures},null,2));if(failures.length)process.exitCode=1;
