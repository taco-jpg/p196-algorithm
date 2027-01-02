// Concrete all-parameter identities are proved symbolically in CyclotomicCountRepair.lean.
// This checker independently uses ordinary decimal-string reversal and exact BigInt.
const rev=n=>BigInt(n.toString().split('').reverse().join(''));
const f=n=>n+rev(n);
const geom=(Y,m)=>{let r=0n;for(let i=0;i<m;i++)r=1n+Y*r;return r};
function val(X,L){let n=0n;for(let i=L.length-1;i>=0;i--)n=L[i]+X*n;return n}
function assert(b,msg){if(!b)throw Error(msg)}
let count=0,columns=0,ranks=0,k2=0;
for(let k=2;k<=18;k++)for(let m=2;m<=22;m++){
 const Z=10n**BigInt(k),Y=Z**3n;
 const N=2n*(Z-1n)*(Z*Z+1n)*(Y+1n)*geom(Y,m);
 const T=4n*(Z-1n)*(Z*Z+1n)*geom(Y,m+1);
 const W=T+11n*Z*Z-8n*Y-3n*Y**BigInt(m);
 const F=11n*(Z-1n)*((Z*Z+1n)*geom(Y,m+1)-Z*Z);
 const rep=(p,n)=>Array.from({length:n},()=>p).flat();
 const nW=[Z-2n,1n,Z-2n,Z-3n,3n,Z-4n,...rep([Z-1n,3n,Z-4n],m-2),1n,2n,Z-2n,1n];
 const wW=[Z-4n,3n,7n,Z-8n,3n,Z-4n,...rep([Z-1n,3n,Z-4n],m-2),Z-4n,3n,Z-4n,3n];
 const fW=[Z-11n,10n,0n,Z-11n,10n,Z-11n,...rep([Z-1n,10n,Z-11n],m-2),Z-1n,10n,Z-11n,10n];
 const L=(3*m+3)*k+1;
 assert(N===val(Z,nW)&&W===val(Z,wW)&&F===val(Z,fW),'word polynomial');
 assert(N.toString().length===L&&W.toString().length===L&&F.toString().length===L+1,'true widths');
 assert(N!==rev(N)&&W!==rev(W)&&F!==rev(F),'safety');
 assert(f(N)===F&&f(W)===F,'actual shared next');
 assert(N%(Z**4n-1n)===0n,'rank4k');
 if(m%2===0){assert(W%(Z*Z-1n)===0n,'rank2k');ranks++}
 assert(f(T)-F===11n*Z*Z*(Z-1n),'exact one-pulse difference');
 count++; columns+=3*L+1; if(k===2)k2++;
}
console.log({count,columns,ranks,k2});
