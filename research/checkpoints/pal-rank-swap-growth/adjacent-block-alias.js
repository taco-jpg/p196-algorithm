'use strict';
const pow=n=>10n**BigInt(n), rev=n=>BigInt([...String(n)].reverse().join('')), f=n=>n+rev(n);
const pad=(x,d)=>String(x).padStart(d,'0'), assert=x=>{if(!x)throw Error('assertion')};
function row(A,B,v,m){
 let h=String(A).length,d=String(B-1n).length,u=2*v+m+d-h,U=pow(u),W=pow(v)*(pow(m)-1n);
 let g=v-h,r=m-d,lo=pow(d)-B,hi=B-1n;
 assert(g>=0&&r>=0&&lo>=0n);
 let text=String(A)+'0'.repeat(g)+pad(hi,d)+'9'.repeat(r)+pad(lo,d)+'0'.repeat(g)+String(A);
 let N=A*(U+1n)+B*W,Ar=rev(A),Br=pow(d)-rev(B-1n);
 let exactReverse=Ar*(U+1n)+Br*W;
 assert(BigInt(text)===N&&text.length===u+h&&rev(N)===exactReverse);
 return {N,exactReverse,step:(A+Ar)*(U+1n)+(B+Br)*W,U,W,h,d,u,text};
}
let cases=0;
for(let v=5;v<=18;v++) for(let m=5;m<=22;m++){
 let a=row(29n,302n,v,m),b=row(110n,1100n,v,m),c=row(121n,1199n,v,m);
 assert(a.u===b.u&&b.u===c.u&&a.text.length+1===b.text.length);
 assert(f(a.N)===c.N&&f(b.N)===c.N&&a.step===b.step);
 assert(a.N!==rev(a.N)&&b.N!==rev(b.N)&&c.N!==rev(c.N));
 cases++;
}
let palCases=0;
for(let v=6;v<=20;v++) for(let m=6;m<=24;m++){
 let a=row(29n,3212n,v,m),b=row(110n,10090n,v,m),c=row(121n,12089n,v,m);
 let P=row(11n,1099n,v,m),t=row(110n,10990n,v,m);
 assert(a.u===b.u&&b.u===c.u&&c.u===P.u&&P.u===t.u);
 assert(a.text.length+1===b.text.length&&b.text.length===t.text.length);
 assert(f(a.N)===c.N&&f(b.N)===c.N&&f(t.N)===c.N);
 assert(P.N===rev(P.N)&&t.N===10n*P.N);
 assert([a.N,b.N,c.N,t.N].every(x=>x!==rev(x)));
 palCases++;
}
console.log('PASS',cases,palCases);
