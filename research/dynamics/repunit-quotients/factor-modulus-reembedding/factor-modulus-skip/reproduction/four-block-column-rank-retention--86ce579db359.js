'use strict';
const R=(n,p=String(n).length)=>BigInt([...String(n).padStart(p,'0')].reverse().join(''));
const assert=(x,msg)=>{if(!x)throw Error(msg)};
const growth=(n,m)=>+(String(m).length>String(n).length);
let reps=0,rows=0,cols=0;
for(let k of [2,3,4,7,17,40,100])for(let gap of [2,4,6,20,60]){
 let j=k+gap,p=j+k+1,Q=10n**BigInt(p),T=10n**BigInt(j),S=10n**BigInt(k),d=9n*(T-S);
 let N0=(9n*Q/10n)*Q**3n+(Q/10n-1n-9n*T)*Q**2n+9n*T*Q;
 let N1=N0+R(N0),N2=N1+R(N1),N3=N2+R(N2),N4=N3+R(N3),D=88n*T+22n*S;
 assert(N1===(9n*Q/10n)*Q**3n+(Q/10n-d)*Q**2n+(d-10n)*Q+9n,'N1 exact');
 assert(R(Q/10n-d,p)===9n*T+2n*S-10n,'R B1');
 assert(R(d-10n,p)===Q/10n-9n*T-2n*S,'R C1');
 assert(N2===Q**4n+8n*Q/10n*Q**3n+(Q/5n-18n*T+7n*S)*Q**2n+(18n*T-7n*S-20n)*Q+18n,'N2 exact');
 assert(R(Q/5n-(18n*T-7n*S),p)===7n*T+29n*S/10n-9n,'R B2');
 assert(R(18n*T-7n*S-20n,p)===9n*Q/100n-7n*T-29n*S/10n,'R C2');
 assert(N3===9n*Q**4n+(9n*Q/10n+1n)*Q**3n+(Q/10n-D)*Q**2n+(D-110n)*Q+99n,'N3 exact');
 assert(R(Q/10n-D,p)===11n*T-R(D,p)-10n,'R B3');
 assert(R(D-110n,p)===R(D,p)+99n*Q/1000n-11n*T,'R C3');
 assert([N0,N1,N2,N3].every(n=>n%(Q-1n)===0n),'true rank retention');
 assert(N4%(Q-1n)===89n*Q/100n+10n,'literal rank loss');
 assert([N1,N2,N3,N4].map((n,i)=>growth([N0,N1,N2,N3][i],n)).join('')==='0101','FGFG true');
 for(let n of [N0,N1,N2,N3,N4]){assert(n!==R(n),'safe literal row');rows++;cols+=Math.floor(String(n).length/2)}
 reps++;
}
console.log(JSON.stringify({reps,rows,cols}));