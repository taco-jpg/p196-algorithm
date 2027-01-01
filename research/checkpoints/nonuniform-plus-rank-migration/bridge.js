const assert=require('node:assert/strict');
const p=n=>10n**BigInt(n),rev=n=>BigInt([...String(n)].reverse().join('')),R=(x,d)=>BigInt([...String(x).padStart(d,'0')].reverse().join(''));
function test(r,ps,amps,m){let P=p(r),X=p(m),Y=10n*X,d=r+2,H=0n,hd=Array(r).fill(0);
for(let t=0;t<ps.length;t++){let j=ps[t],k=r-2-j,a=amps[t];assert(j>0&&k>j&&k<r-1);assert(!hd[j]&&!hd[k]);hd[j]=a;hd[k]=9-a}
for(let i=0;i<r;i++){assert(hd[i]<=8);assert(!(hd[i]&&hd[i+1]));H+=BigInt(hd[i])*p(i)}
assert(H>0n&&hd[0]===0&&hd[r-1]===0);
let f=Array(d).fill(0),h=Array(d).fill(9);f[0]=5;f[d-1]=1;
for(let i=0;i<r;i++)if(hd[i]){h[i+2]=9-hd[i];f[i+2]=h[i+2];assert.equal(f[d-1-(i+2)],0)}
let e=Array(d);for(let i=0;i<d;i++)e[d-1-i]=h[i]-f[i];
assert(e.every(x=>x>=0&&x<=9));let dec=a=>BigInt(a.slice().reverse().join('')),F=dec(f),A=F+1n,E=dec(e),J=R(H,r),D=p(0)*0n;
let b=0,B=0n;for(let i=0;i<d;i++){b=Number(f[i]+e[i]+b>=10);if(i<d-1)B=10n*B+BigInt(b)}assert.equal(b,0);
for(let q of ps){let k=r-2-q;D+=p(q+1)+p(k+1)}assert.equal(B,(10n*P-1n)/9n-D);
let n=(X-1n)*(A*X-E),n1=n+rev(n),n2=n1+rev(n1),k=P-H;
assert.equal(A+R(E,d),100n*k);assert.equal(E+R(F,d)-p(d),-1n-J);assert.equal(9n*B,10n*k-1n-J);
assert.equal(n1,(Y+1n)*(k*Y-1n-J));
let v=0;while(H%p(v+1)===0n)v++;
let AA=2n*P-2n*H,aa=9n*P/10n-2n-2n*(H+J),EE=11n*p(r-v-1)-2n*(J+1n);
assert.equal(n2,AA*Y*Y+aa*Y+EE);assert.equal(n1.toString().length-n.toString().length,0);assert.equal(n2.toString().length-n1.toString().length,1);for(let x of [n,n1,n2])assert.notEqual(x,rev(x));assert.notEqual(EE,0n);assert.notEqual(AA+10n*aa+100n*EE,0n);assert.equal((AA-aa+EE+9n)%9n,4n);
}
let checked=0;
for(let r of [9,12,17,24,35,50])for(let m of [3*r+8,4*r+11]){
let max=Math.floor((r-4)/2),ps=[];for(let i=1;i<=max;i+=2)if((r-2-i)-i>1)ps.push(i);
for(let k=1;k<=ps.length;k++)for(let mode=0;mode<3;mode++){let amps=ps.slice(0,k).map((x,i)=>1+((mode*3+i*5)%8));test(r,ps.slice(0,k),amps,m);checked++}}
console.log(JSON.stringify({checked,clocks:2*checked,safe:3*checked}));
