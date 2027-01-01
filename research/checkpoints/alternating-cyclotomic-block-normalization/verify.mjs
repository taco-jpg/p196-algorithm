const rev=(n,w=0)=>BigInt(String(n).padStart(w,"0").split("").reverse().join("")),ten=k=>10n**BigInt(k),ck=(q,s)=>{if(!q)throw Error(s)};
function encode(H,U,W,p,j){let Q=ten(p),N=H;for(let i=1;i<j;i++)N=N*Q+(i===j-1?W:i%2?Q-1n-U:U);return N}
function next(H,U,W,p){let Q=ten(p),d=String(H).length,h=d-p,T=ten(h),RU=rev(U,p),RW=rev(W,p),k=(U+T*(RU+1n))/(Q+1n),V=U+T*(RU+1n)-(Q+1n)*k,H1=H+T*(RW+1n)-k,W1=W+rev(H)-Q*k;return {h,T,k,V,H1,W1}}
let seed=183746219,rand=n=>((seed=Math.imul(1664525,seed)+1013904223>>>0)%n),tests=0,valid=0,alignment=0,degenerate=0;
for(let p=1;p<=6;p++){let Q=ten(p);for(let i=0;i<800;i++){let h=rand(3*p+2),T=ten(h),U=BigInt(rand(Number(Q))),W=BigInt(rand(Number(Q))),A=BigInt(rand(Number(Q-Q/10n)))+Q/10n,S=(Q-1n-U)*Q+U;
let H=A*T+((h<=2*p&&i%2)?S%T:BigInt(rand(Number(T>1000000000n?1000000000n:T))));if(h>10){let num=String(H);H=BigInt(num.slice(0,p)+Array.from({length:h},()=>rand(10)).join(""))}
let j=3+2*rand(5),N=encode(H,U,W,p,j),r=next(H,U,W,p);
if(r.V<Q&&r.W1>=0n&&r.W1<Q&&r.H1>0n){ck(N+rev(N)===encode(r.H1,r.V,r.W1,p,j),"literal recurrence");valid++}
if(r.V===Q)degenerate++;
let S1=(Q-1n-r.V)*Q+r.V;ck(r.H1-S1===H-S+r.T*((rev(W,p)+1n)+(Q-1n)*(rev(U,p)+1n))-Q*Q*r.k,"defect identity");
if(h<=2*p&&H%T===S%T){let a0=H/T,x=S%T,vpref=rev(x,h),e=r.k-vpref;ck(e===0n||e===1n,"body carry");ck(r.W1===W+rev(a0,p)-Q*e,"W recurrence");let b=x<r.k?1n:0n;ck(r.H1/T===a0+rev(W,p)+1n-b,"A recurrence");alignment++}tests++}}
let norm=0,reblock=0;for(let p=1;p<=6;p++){let Q=ten(p);for(let h=3*p+1;h<=3*p+3;h++)for(let i=0;i<100;i++){let T=ten(h),U=BigInt(rand(Number(Q))),W=BigInt(rand(Number(Q))),W1=BigInt(rand(Number(Q))),k=(U+T*(rev(U,p)+1n))/(Q+1n),rh=Q*k+W1-W;if(rh<0n||rh>=Q*T)continue;let H=rev(rh,p+h);if(String(H).length!==p+h)continue;let r=next(H,U,W,p);ck(r.W1===W1,"W");let S=(Q-1n-U)*Q+U;ck(H%(Q*Q)===S,"auto absorb");ck(encode(H,U,W,p,5)===encode(H/(Q*Q),U,W,p,7),"reblock");norm++}}
console.log(JSON.stringify({tests,valid,alignment,degenerate,norm}));
