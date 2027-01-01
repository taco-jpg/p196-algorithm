const assert=require('node:assert/strict');
const pow=n=>10n**BigInt(n),rev=n=>BigInt([...String(n)].reverse().join('')),R=(n,w)=>BigInt([...String(n).padStart(w,'0')].reverse().join(''));
let cases=0,maxT=0,carry0=0,carry1=0;
function check(P){
 let p=P.length,m=p+7,X=pow(m),Y=10n*X,d=Number(P[0]),Pn=BigInt(P),b=9n*X/10n+89n,V=9n*X/1000n+1000n*Pn+1n,B=b+V+1n,U=b+V;
 assert.equal(P,[...P].reverse().join(''));assert.ok(d<=8);
 assert.equal(R(V,m),10n*V+X/100n+890n);
 let N=(X-1n)*(b*X+B),N1=N+rev(N),N2=N1+rev(N1),N3=N2+rev(N2);
 let comp=[...P].map(z=>9-Number(z)).join(''),Q=BigInt('1809'+comp+'917'+'9290'+P+'082');
 assert.equal(N1,(Y-1n)*Q);assert.notEqual(N%(Y-1n),0n);assert.equal(N1%(X-1n),99n*X/100n);
 for(let [i,n] of [N,N1,N2,N3].entries()){assert.equal(String(n).length,3*m+i);assert.notEqual(n,rev(n))}
 let M=11n*Pn,RM=R(M,p+1),J=M+10n*RM,RJ=R(J,p+2),D=pow(p+2),a=+(J+9n*pow(p+1)+9n>=D),T=J+9n*pow(p+1)+9n-BigInt(a)*D;
 let H2=X/100n-10000n*M-10119n,W2=199n*X/1000n+1000n*J+9921n,L2=791n*X/1000n-1000n*M-1001n;
 assert.ok([H2,W2,L2].every(v=>v>=0n&&v<X));assert.equal(N2,10n*X**3n+H2*X**2n+W2*X+L2);
 let RH2=18899n*X/100000n-100n*RM-100n,RL2=9999n*X/10000n-1000n*RM-903n,RW2=129n*X/1000n+100n*R(T,p+2)+91n-89n*BigInt(a);
 assert.equal(R(H2,m),RH2);assert.equal(R(L2,m),RL2);assert.equal(R(W2,m),RW2);
 if(d===0){let C=-109987911n-1089000000n*BigInt(a);assert.equal((100000n*N3-C-100000000n*(RJ-J))%(Y-1n),0n);if(a)carry1++;else carry0++}
 else{assert.equal(a,1);let t=0,js=String(J).padStart(p+2,'0');while(t<p&&js.at(-2-t)==='9')t++;maxT=Math.max(maxT,t);
 assert.equal(R(T,p+2),RJ-2n*pow(p+1)+11n*pow(p-t)-1n);
 assert.equal((100000n*N3+1198988021n-100000000n*(RJ-J)-11n*Y/pow(t))%(Y-1n),0n)}
 
 assert.notEqual(N3%(Y-1n),0n);
 let H3=X-10000n*J-100406n,W3=99n*X/1000n+1000n*J+10000n*R(T,p+2)+19040n-8900n*BigInt(a),L3=69n*X/100n-1000n*J-11000n;
 assert.ok([H3,W3,L3].every(v=>v>=0n&&v<X));assert.equal(N3,109n*X**3n+H3*X**2n+W3*X+L3);
 assert.ok(J+10n<D);let K=R(J+10n,p+2);let RH3=496n*X/1000n-1n-10n*K,RL3=X/1000n-100n*K-14n,RW3=R(W3,m);
 assert.equal(R(H3,m),RH3);assert.equal(R(L3,m),RL3);assert.ok(RW3<X/10n);
 let N4=N3+rev(N3),Z=100n*X,C4=a?-1100407357910n:-1091507357910n;
 assert.equal((100000000n*N4-100000000n*(-991n*J+100n*R(T,p+2)-10010n*K+10n*RW3)-C4)%(Z-1n),0n);
 assert.notEqual(N4%(Z-1n),0n);cases++;

}
for(let p of [...Array.from({length:30},(_,i)=>i+1),51,100,251]){
 for(let d=0;d<=8;d++){
  if(p===1){check(String(d));continue}
  for(let z=0;z<13;z++){
   let h=Math.floor(p/2),left=String(d)+Array.from({length:h-1},(_,i)=>String(z<10?z:(i*7+i*i+z*3)%10)).join('');
   check(left+(p%2?String(z%10):'')+[...left].reverse().join(''))
  }
 }
}
console.log(JSON.stringify({cases,actualG:3*cases,safeRows:4*cases,firstGain:cases,rankReentry:0,maxT,carry0,carry1}));