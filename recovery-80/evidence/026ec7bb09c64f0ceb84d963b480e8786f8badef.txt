const R=(n,j)=>BigInt(String(n).padStart(j,'0').split('').reverse().join('')),f=n=>n+R(n,String(n).length),pal=n=>n===R(n,String(n).length);let count=0,fg=0,gg=0,extra=0;
for(let k of [2,3,4]){let Q=10n**BigInt(k),xs=k===2?Array.from({length:90},(_,i)=>BigInt(i+10)):[Q-1n,55n*Q/100n-1n,Q-2n,55n*Q/100n,5n*Q/10n,6n*Q/10n-1n,Q/10n];
for(let p of [1,2,3]){let B=10n**BigInt(p);for(let X of xs)for(let A=0n;A<B;A++){let N=Q*(X*B+A),S=f(N),T=f(S),U=A+R(A,p),e=U/B,E=U-e*B;
let overflow=X+e===Q;
let S0=overflow?Q*Q*B+Q*(E+1n)-1n:(X+e)*B*Q+E*Q+R(X,k);
let C=E+1n+10n*R(E,p)-10n*B;
let T0=overflow?Q*(11n*Q*B+C):(2n*X+e)*B*Q+Q*(E+R(E,p))+R(X,k)+R(X+e,k);
let gate=e===1n&&(X===Q-1n||X===55n*Q/100n-1n);
if(S!==S0||T!==T0||((T%Q===0n)!==gate))throw Error('formula');
if(gate){if(pal(N)||pal(S)||pal(T)||String(T)[0]!=='1'||String(f(T)).at(-1)!=='1')throw Error('safety');if(overflow){gg++;if(C%11n!==0n)throw Error('11');if(C===0n&&!pal(f(T)))throw Error('zero debt');if(T%(10n*Q)===0n)extra++;}else fg++;}
count++;
}}}console.log(JSON.stringify({count,fg,gg,extra}));