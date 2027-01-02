// Exact BigInt replay, not a proof of recurrence.
const rev=n=>BigInt([...String(n)].reverse().join(""));
const f=n=>n+rev(n);
const safe=n=>n>0n&&n!==rev(n);
const assert=x=>{if(!x)throw Error("literal check failed")};
let cases=0,rows=0;
for(let s=3n;s<=31n;s+=2n){
 const Z=10n**s,R=Z**3n,M=Z-1n,W=(10n*Z-1n)/11n,V=M-W;
 const d0=W*Z*Z+V*Z+M;
 const d1=R+(W-1n)*Z*Z+(2n*V+1n)*Z+W-1n;
 assert(f(d0)===d1&&f(d1)===10n*R-1n);
 const ns=[(R+1n)*d0,(R+1n)*d1,(R+1n)*(10n*R-1n),11n*R*(10n*R-1n)];
 assert(ns[0]%(Z*Z-1n)===0n&&ns[1]%(Z*Z-1n)===0n);
 assert(ns[2]%(10n*R-1n)===0n&&ns[2]%M===18n);
 for(let i=0;i<4;i++){
   assert(safe(ns[i])&&String(ns[i]).length===Number(6n*s)+i);rows++;
   if(i<3)assert(f(ns[i])===ns[i+1]);
 }
 cases++;
}
console.log("PASS "+cases+" symbolic-parameter samples, "+rows+" literal safe rows");
