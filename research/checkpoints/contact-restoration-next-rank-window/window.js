const p=n=>10n**BigInt(n),rev=n=>BigInt([...String(n)].reverse().join(""));
function norm(c,k){while(k&&c.every(x=>x%10n===0n)){c=c.map(x=>x/10n);k--}return{c,k}}
function data(s){let {c,k}=s,b=[],prev=0;for(let x of c){prev=+(x-BigInt(prev)<0n);b.push(prev)}let top=c.at(-1)-BigInt(b.at(-2));if(top<=0n)throw Error("top");return {b,d:String(top).length,origD:String(top).length-k}}
function st(s){let {c,k}=s,{b,d}=data(s),last=c.length-1,rr=[];
 for(let j=0;j<=last;j++){let bp=j?b[j-1]:0,bc=b[j],v=c[j]-BigInt(bp),z=(v<0n?-v:v)-BigInt(bc),h=String(z).length,e=Math.max(0,h-d),r=BigInt(bc-bp)*p(d+e)+BigInt(1-2*bc)*rev(z)*p(d-h+e);rr[last-j]=[r,e]}
 let K=Math.max(k,...rr.map(x=>x[1]));return norm(c.map((x,i)=>x*p(K-k)+rr[i][0]*p(K-rr[i][1])),K)
}
function ev(s,Q){return s.c.reduce((a,x,i)=>a+x*Q**BigInt(i),0n)/p(s.k)}
function rem(s,z){let M=BigInt(z),c=s.c;return [c[0]*M*M+c[2]*M+c[4],c[1]*M*M+c[3]*M]}

const assert=require("node:assert/strict");
let s=norm([-410300n,4109897n,4032930n,-41098970n,799700n],2),rows=[];
for(let t=7;t<=16;t++){
 let D=data(s).origD;rows.push({t,s,D});
 for(let m of [20,31,60]){
  let Q=p(m),N=ev(s,Q);assert.equal(String(N).length,4*m+D);assert.notEqual(N,rev(N));
  if(t<16)assert.equal(ev(st(s),Q),N+rev(N));
 }
 assert.ok(s.c.every(x=>String(x<0n?-x:x).length<20));
 if(t<16)s=st(s);
}
assert.deepEqual(rows.map(x=>x.D),[4,5,5,6,6,6,6,7,7,8]);
assert.ok(rows.every(({s})=>s.c[3]===-10n*s.c[1]));
// Symbolic digit at position alpha*m+beta in N=s(Q).
// Multiply N by 10^s.k, which shifts the queried position by s.k;
// sign-normalized fixed caps supply low digits and either 0 or 9
// at high offsets. The result is exact for every m>=20 for
// the offsets used here.
function dig(s,alpha,beta){
 let {b}=data(s),j=alpha,off=beta+s.k,high=false;
 if(off<0){j--;high=true;assert.ok(20+off>=String(s.c[j]<0n?-s.c[j]:s.c[j]).length)}
 if(j<0||j>=s.c.length)return 0;
 let bc=b[j],bp=j?b[j-1]:0,v=s.c[j]-BigInt(bp),z=(v<0n?-v:v)-BigInt(bc);
 let u=high?0:Number(z/p(off)%10n);return bc?9-u:u;
}
function q(r,a,b){return dig(r.s,a,b)+dig(r.s,4-a,r.D-1-b)}
let R=t=>rows[t-7],sums=[];
for(let t=10;t<=13;t++){let x=R(t),sum=q(x,0,0)+q(x,2,2);sums.push(sum);assert.notEqual(sum,18);assert.ok(![9,18].includes(q(x,0,0)))}
assert.deepEqual(sums,[5,10,21,24]);
let x=R(10);assert.deepEqual([dig(x.s,4,5),dig(x.s,4,4),dig(x.s,0,1),dig(x.s,0,0)],[1,2,0,1]);
let odd=[];
for(let [t,j] of [[14,3],[15,1]]){let x=R(t),S0=q(x,0,0)+dig(x.s,2,3),sum=q(x,0,j)+q(x,2,3-j);odd.push({t,S0,sum});assert.ok(S0<=26);assert.ok(sum%10>=1&&sum%10<=5)}
assert.deepEqual(odd,[{t:14,S0:15,sum:14},{t:15,S0:21,sum:21}]);
x=R(16);let T0=q(x,0,0)+q(x,1,2)+q(x,1,1)+q(x,2,3),T1=q(x,0,1)+q(x,1,3)+q(x,1,0)+q(x,2,2);
assert.deepEqual([T0,T1],[42,43]);
// No literal factor 1000Q²-1 anywhere in the natural separated window:
// clearing the coefficient denominators and 1000² leaves these
// nonzero linear remainders, strictly smaller in absolute value
// than the factor for m>=20.
let literal=[];
for(let x of rows){let r=rem(x.s,1000);assert.ok(r.some(v=>v!==0n));let max=r.reduce((a,v)=>a+(v<0n?-v:v),0n);assert.ok(max<p(19));literal.push(r.map(String))}
console.log(JSON.stringify({widthConstants:rows.map(x=>x.D),sums,odd,fourBlock:[T0,T1],literal}));
