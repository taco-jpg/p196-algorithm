// Literal odd->even rank crossing, regression only; theorem in ConstantRankCrossingOdd.lean.
const rev=n=>BigInt(n.toString().split('').reverse().join(''));
const f=n=>n+rev(n);
const width=n=>n.toString().length;
const safe=n=>{if(n===rev(n))throw Error('palindrome: '+n)};
const eq=(a,b,msg)=>{if(a!==b)throw Error(msg+': '+a+' != '+b)};
let cases=0, safeRows=0;
for(let t=1;t<=8;t++)for(let h=6;h<=9;h++)for(let k=h;k<=9;k++){
 const r=2*t+1,R=10n**BigInt(r),Z=100n**BigInt(t);
 const X=String(h)+(String(10-h)+String(h-1)).repeat(t-1)+String(10-h)+String(h-2);
 const c=20-2*h,Q=BigInt(X+String(c)+X.split('').reverse().join(''));
 const c0=11n*BigInt(X)+BigInt(22-2*h);
 let b=BigInt(k-h);
 for(let i=1;i<=t;i++)b+=BigInt(9-Number(X[i]))*10n**BigInt(i);
 const N=(R-1n)*(BigInt(k)*R+b+1n),N1=f(N),N2=f(N1),rep=10n*Q;
 const d=N.toString().split('').map(Number);
 eq(width(N),2*r+1,'source width');eq(width(N1),2*r+2,'first growth');
 eq(width(N2),2*r+2+Number(h===9),'second width');eq(width(rep),2*r+2,'rep width');
 for(let i=0;i<r;i++)eq(d[i]+d[d.length-1-i],Number(X[i])+((i===0||i>t)?9:0),'physical fold');
 eq(2*d[r],c,'physical center');
 eq(N2,11n*Q,'literal f²');eq(f(rep),N2,'literal common image');
 eq(N2,(10n*R-1n)*c0,'new rank factor');
 eq(c0,BigInt(10*h+11)*Z-BigInt(h),'quotient closed');
 if(h===9)eq(N2,(10n*R-1n)*(10n*R+Z-10n+1n),'literal next overlap');
 for(const x of [N,N1,N2,rep]){safe(x);safeRows++;}
 cases++;
}
console.log('PASS',cases,'cases',safeRows,'safe rows');
