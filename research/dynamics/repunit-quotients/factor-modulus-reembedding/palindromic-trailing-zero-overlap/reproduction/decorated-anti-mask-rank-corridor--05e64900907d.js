'use strict';
const pow=k=>10n**BigInt(k), rev=n=>BigInt([...String(n)].reverse().join('')), f=n=>n+rev(n);
const raw=n=>{const d=[...String(n)].map(Number);return d.map((x,i)=>x+d[d.length-1-i]);};
const K=(a,b)=>(pow(a)-1n)*(pow(b)-1n);
const rep=(x,k)=>String(x).repeat(k);
let nCases=0, cols=0, cCases=0, palCase=0;
for(let a=3;a<=22;a++)for(let b=2;b<a;b++)for(let t=0;t<b;t++)for(let l=1;l<=9;l++){
 let A=a+t,B=b-t,L=a+b,H=pow(a),U=pow(L-1),P=pow(b),
 n=BigInt(l)*K(A,B)/9n+H,
 s=rep(l,B)+rep(0,t)+rep(9,a-B)+rep(9-l,B-1)+String(10-l),
 q=[10,...Array(b-1).fill(9),...Array(a-b).fill(18),...Array(b-1).fill(9),10],
 y=11n*U+H-P;
 if(String(n)!==s||s.length!==L||raw(n).join()!=q.join()||f(n)!==y||n===rev(n)||y===rev(y))throw Error('corridor '+[a,b,t,l]);
 nCases++;cols+=L;
 for(let c=1;c<=9;c++){
  let canon=pow(L)-P+BigInt(c), z=f(canon);if(z===rev(z)||String(z).length!==L+1)throw Error('common successor '+[a,b,c]);
  if(l>=c){let m=n+BigInt(c-1);if(String(m).length!==L||raw(m).join()!=raw(canon).join()||f(m)!==z||m===rev(m))throw Error('low '+[a,b,t,l,c]);cCases++;}
  if(l<=10-c){let m=n+BigInt(c-1)*U;if(String(m).length!==L||raw(m).join()!=raw(canon).join()||f(m)!==z||m===rev(m))throw Error('high '+[a,b,t,l,c]);cCases++;}
 }
}
for(let a=5;a<=40;a++)for(let b=3;b+2<=a;b++){
 let L=a+b-1,H=pow(a),P=pow(b),U=pow(L),
 d=pow(L+1)-P+9n,E=U+1n+(H-P)/9n,N=99n*E,M=81n*E;
 if(E!==rev(E)||f(f(d))!==N||f(M)!==N||d===rev(d)||f(d)===rev(f(d))||M===rev(M)||N===rev(N))throw Error('pal '+[a,b]);
 palCase++;
}
console.log('PASS',nCases,cols,cCases,palCase);