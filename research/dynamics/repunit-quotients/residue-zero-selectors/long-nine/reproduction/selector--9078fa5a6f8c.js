const assert=require("node:assert/strict");
const p=n=>10n**BigInt(n),mod=(x,m)=>((x%m)+m)%m,rev=x=>BigInt([...String(x)].reverse().join(''));
function eg(a,b){if(b===0n)return [a,1n,0n];let [g,x,y]=eg(b,a%b);return [g,y,x-a/b*y]}
function gcd(a,b){return eg(a,b)[0]}
function selector(n,r,start,rho){
 let s=String(n),L=s.length,h=Math.floor(L/2),M=p(r)-1n;
 assert.ok(start>=1&&start+13*r<=h);
 let raw=Array.from({length:h},(_,i)=>+s[i]+ +s[L-1-i]);
 for(let i=start;i<start+13*r;i++)assert.equal(raw[i],9);
 let ds=[...s].map(Number);
 for(let i=start;i<start+13*r;i++){ds[L-1-i]=0;ds[i]=9}
 let base=BigInt(ds.join('')),w=i=>mod(p(i)-p(L-1-i),M),diff=mod(rho-base,M),g=gcd(99n,M),fix=0n;
 if(diff%g!==0n){
  for(let j=1n;j<=10n;j++)if((diff-j*w(start))%g===0n){fix=j;break}
  assert.notEqual(fix,0n);
 } 
 diff=mod(diff-fix*w(start),M);assert.equal(diff%g,0n);
 let reduced=M/g,t=0n;if(reduced>1n){let [gg,u]=eg(99n/g,reduced);assert.equal(gg,1n);t=mod(u*(diff/g),reduced)}
 let coeff=Array(r).fill(90);
 for(let j=0;j<r;j++){let d=Number(t/p(j)%10n),i=((L-2-j)%r+r)%r;
  coeff[i]-=10*d;coeff[(i+1)%r]+=d;
 }
 coeff[start%r]+=Number(fix);assert.ok(coeff.every(x=>0<=x&&x<=109));
 let rem=coeff.slice();
 for(let i=start;i<start+13*r;i++){let z=i%r,d=Math.min(9,rem[z]);rem[z]-=d;ds[L-1-i]=d;ds[i]=9-d}
 assert.ok(rem.every(x=>x===0));
 let alias=BigInt(ds.join(''));assert.equal(String(alias).length,L);assert.equal(alias%M,mod(rho,M));
 for(let i=0;i<h;i++)assert.equal(ds[i]+ds[L-1-i],raw[i]);
 if(L%2)assert.equal(ds[h],+s[h]);
 assert.equal(alias+rev(alias),n+rev(n));
 return alias;
}
let cases=0,correctionCases=0;
for(let r of [1,2,3,4,5,6,7,8,11,12,15,20,33,50]){
 for(let parity of [0,1])for(let shift of [1,2,4])for(let z=0;z<3;z++){
  let h=13*r+shift+4,L=2*h+parity,ds=Array(L).fill(0);ds[0]=1+z;ds[L-1]=9-z;
  for(let i=1;i<h;i++){if(i>=shift&&i<shift+13*r){let a=(i*7+z*3)%10;ds[i]=a;ds[L-1-i]=9-a}else{ds[i]=(i*3+z)%10;ds[L-1-i]=(i*7+z*2)%10}}
  if(parity)ds[h]=z+3;
  let n=BigInt(ds.join('')),M=p(r)-1n,G=(r%2===0&&L%2===1)?99n:9n;
  for(let j=0;j<3;j++){let t=mod(n+G*(p(r+2)+BigInt(j*13+z*37)),M);selector(n,r,shift,t);cases++}
 }
}
console.log(JSON.stringify({cases,stockMultiple:13,allSameNext:true}));
