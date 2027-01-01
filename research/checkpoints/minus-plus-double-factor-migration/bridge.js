const assert=require('node:assert/strict');
const p=x=>10n**BigInt(x),rev=n=>BigInt([...String(n)].reverse().join('')),R=(x,d)=>BigInt([...String(x).padStart(d,'0')].reverse().join(''));
let cases=0,disjointClocks=0,overlapRetain=0,overlapLoss=0;
for(let r of [1,2,3,5,8,13,21,40])for(let m of [3*r+8,4*r+11,5*r+13])for(let mode=0;mode<3;mode++){
let P=p(r),X=p(m),Y=10n*X,Z=P*Y,d=r+2;
let half=Array.from({length:Math.ceil(r/2)},(_,i)=>mode===0?'0':mode===1?'9':String((7*i+3*r)%10));
let U=half.concat(half.slice(0,Math.floor(r/2)).reverse()).join(''),F=BigInt('1'+U+'5'),A=F+1n,E=R(p(d)-1n-F,d);
assert.equal(U.length,r);assert.equal(A+R(E,d),p(d));
let B=0n,b=0,ff=F,ee=E;for(let i=0;i<d;i++){b=Number((ff%10n)+(ee%10n)+BigInt(b)>=10n);ff/=10n;ee/=10n;if(i<d-1)B=10n*B+BigInt(b)}assert.equal(b,0);assert.equal(B,(10n*P-1n)/9n);
let n=(X-1n)*(A*X-E),w=n.toString().length,n1=n+rev(n),n2=n1+rev(n1),n3=n2+rev(n2);
assert.equal(n1,(Y+1n)*(Z-1n));assert.equal(n2,11n*Y*(Z-1n));assert.equal(n3,(11n*Y+99n)*(Z-1n));assert.notEqual(n%(Y+1n),0n);assert.notEqual(n%(Z-1n),0n);
assert.equal(n1.toString().length-w,1);assert.equal(n2.toString().length-n1.toString().length,1);assert.equal(n3.toString().length-n2.toString().length,0);
for(let x of [n,n1,n2,n3])assert.notEqual(x,rev(x));cases++;
let M=11n*Y+99n,N=n3,j=0;while(M<Z){assert(M%9n===2n);let M1=M+p((M-1n).toString().length)-rev(M-1n);assert.equal(N+rev(N),M1*(Z-1n));assert.notEqual(N,rev(N));M=M1;N=M*(Z-1n);disjointClocks++;j++;assert(j<5*r+20)}
// first overlap only, exact carry event. No claim subsequent renewal.
let q=M/Z,e=M%Z;if(e>q+1n){let dd=q.toString().length,borrowFree=true,a=e-1n,b=q;for(let i=0;i<dd;i++){if(a%10n<b%10n)borrowFree=false;a/=10n;b/=10n}
let NEXT=N+rev(N);if(borrowFree){let M1=M+p(dd)*(Z-R(e-1n,(Z-1n).toString().length))-rev(q);assert.equal(NEXT,M1*(Z-1n));assert.notEqual(N,rev(N));overlapRetain++}else{assert.notEqual(NEXT%(Z-1n),0n);assert.notEqual(N,rev(N));overlapLoss++}}
}
console.log(JSON.stringify({cases,bridgeClocks:3*cases,disjointClocks,overlapRetain,overlapLoss}));
