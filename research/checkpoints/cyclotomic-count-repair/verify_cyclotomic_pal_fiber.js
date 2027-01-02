// Direct literal checks of the connected pal-quotient fiber of CyclotomicCountRepair.
const rev=n=>BigInt(n.toString().split('').reverse().join(''));
const f=n=>n+rev(n);
const geom=(Y,m)=>{let r=0n;for(let i=0;i<m;i++)r=1n+Y*r;return r};
const assert=(x,s)=>{if(!x)throw Error(s)};
let count=0,doubles=0,columns=0,k2=0;
for(let k=2;k<=10;k++)for(let m=2;m<=20;m++){
 const Z=10n**BigInt(k),Y=Z**3n,L=(3*m+3)*k+1;
 const N=2n*(Z-1n)*(Z*Z+1n)*(Y+1n)*geom(Y,m);
 const F=11n*(Z-1n)*((Z*Z+1n)*geom(Y,m+1)-Z*Z);
 let A21,A42;
 for(let c=2;c<=8;c++)for(let s=1;s<c&&c+s<=9;s++){
  const C=[c,c-s,c,...Array.from({length:m-1},()=>[c+s,c,c+s]).flat(),c,c-s,c];
  let U=BigInt(C.map(d=>String(d).repeat(k)).join(''));
  assert(U===rev(U),'literal pal quotient');
  let A=9n*U;
  const a=[Z-BigInt(c),BigInt(s-1),Z-BigInt(s),Z-BigInt(s+1),BigInt(s-1),Z-BigInt(s),
    ...Array.from({length:m-2},()=>[Z-1n,BigInt(s-1),Z-BigInt(s)]).flat(),BigInt(s-1),BigInt(s),Z-BigInt(s),BigInt(c-1)];
  let val=0n;for(let i=a.length-1;i>=0;i--)val=a[i]+Z*val;
  assert(A===val,'word polynomial');
  assert(A.toString().length===L&&F.toString().length===L+1,'true width');
  assert(A!==rev(A)&&F!==rev(F)&&N!==rev(N),'safety');
  assert(f(A)===F&&f(N)===F,'actual common next');
  if(c===2&&s===1)A21=A;if(c===4&&s===2)A42=A;
  count++;columns+=2*L+1;if(k===2)k2++;
 }
 assert(A42===2n*A21&&f(A21)===f(A42),'literal doubling gauge');doubles++;
}
console.log({count,doubles,columns,k2});
