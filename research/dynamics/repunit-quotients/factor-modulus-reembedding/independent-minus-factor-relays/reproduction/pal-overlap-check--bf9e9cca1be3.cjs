const assert=require('node:assert/strict');
const P=n=>10n**BigInt(n), rev=n=>BigInt([...String(n)].reverse().join('')),f=n=>n+rev(n),K=(a,b)=>(P(a)-1n)*(P(b)-1n);
let overlap=0,equality=0,adj=0,mixed=0;
function test(a,U,k){const H=P(a),N=(H-1n)*U,Z=11n*H*H-11n*H/P(k);assert.equal(f(N),Z);assert.equal(f(K(a+k,a-k+1)),Z);assert.notEqual(N,rev(N));assert.notEqual(Z,rev(Z));}
for(let a of [3,4,5,8,9,14,21])for(let d of [1,2,5,9]){
 const H=P(a);for(let k=1;k<=Math.floor(a/2);k++){
  let digits=Array(a+1).fill(0);digits[0]=digits[a]=d;digits[k]=digits[a-k]=3;
  let U=BigInt(digits.join(''));test(a,U,k);overlap++;
 }
 if(d>1){test(a,BigInt(d)*(H+1n),a);equality++;}
}
for(let w of [4,5,7,8,11,17,30]){
 let K0=K(w,w-1),H=P(w);
 for(let c of [19,28,37,46,55,64,73,82,91]){
  let U=BigInt(c)*(H/10n-1n),k=c===91?2:1;
  assert.equal(U,rev(U));test(w,U,k);
  if(c===91){assert.equal(f(91n*K0/9n),f(91n*K0));if(w>=7)assert.equal(f(91n*K0),f(55n*K(w+2,w-3)));}
  adj++;
 }
}
for(let b of [4,5,8,15])for(let c of [11n,22n,101n,1001n,1331n]){
 let h=String(c).length;if(b<h)continue;let k=0,x=c-BigInt(String(c)[0]);while(x%10n===0n){k++;x/=10n;}
 let a=b+h-1,U=c*(P(b)+1n);assert.equal(U,rev(U));test(a,U,k);mixed++;
}
console.log(JSON.stringify({arbitraryPalOverlap:overlap,equality,mixedPlus:mixed,adjacentDigitSum10:adj,total:overlap+equality+mixed+adj}));