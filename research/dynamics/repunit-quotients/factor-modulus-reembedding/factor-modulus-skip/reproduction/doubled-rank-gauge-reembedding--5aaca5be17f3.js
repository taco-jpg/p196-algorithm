// Exact independently verified compiler body: 90fc7f3ad3c1b00a6763e4f934961712c1c2ff1c
const result=(()=>{

function row(p,u,w){
 const Q=10n**BigInt(p),R=Q*Q,X=Q**BigInt(u),Y=Q**BigInt(w),h=p/2,t=h-3,D=BigInt("2"+"4".repeat(h-1)+"5".repeat(h-1)+"8"),rv=(x,k=0)=>BigInt(String(x).padStart(k,"0").split("").reverse().join("")),L=11n*Q/10n-rv(D,p),A=11n*(D-1n),B=11n*(Q-D),C=11n*L,J=10n*Q;
 let N2=A*X*X*Y+B*X*Y+C*X-C,N3=N2+rv(N2),E=[A+rv(J-C,p+1)+1n,B+rv(C-1n,p+1)-J,C+rv(B,p+1),rv(A,p+1)-C];
 let [U,V,W,Z]=p===4?["16979","99966","30032","03008"]:["15"+"9".repeat(t+2)+"3"+"4".repeat(t)+"79","99"+"4".repeat(t)+"3"+"9".repeat(t+2)+"56","30"+"5".repeat(t)+"6"+"0".repeat(t+2)+"42","04"+"0".repeat(t+2)+"6"+"5".repeat(t)+"08"];
 [U,V,W,Z]=[U,V,W,Z].map(BigInt);
 let T=U*X*X*Y+V*X*Y+W*X+Z,fold=x=>{let d=Array.from(String(x),Number),m=d.length>>1;return JSON.stringify([d.slice(0,m).map((v,i)=>v+d[d.length-1-i]),d.length%2?2*d[m]:null])};
 let a=(u-1)/2,b=w/2,S=j=>(R**BigInt(j)-1n)/(R-1n);
 let H=U*S(2*a+b+1)+V*Q*S(a+b)+W*Q*S(a)+12n;
 let checks=[N3===E[0]*X*X*Y+E[1]*X*Y+E[2]*X+E[3],U+Z===2n*Q-13n,V+W===13n*Q-2n,T%(R-1n)===0n,T/(R-1n)-1n===H,String(T).length===String(N3).length,fold(T)===fold(N3),T+rv(T)===N3+rv(N3),rv(T)!==T,rv(N3)!==N3];
 if(checks.some(x=>!x))throw Error(JSON.stringify({p,u,w,checks}));
 return {p,u,w,len:String(T).length,caps:[U,V,W,Z].map(String)};
}
let out=[];for(let p=4;p<=24;p+=2)for(let u of [3,5,9])for(let w of [2,4,8])out.push(row(p,u,w));return {n:out.length,first:out[0],last:out.at(-1)};

})();
console.log(JSON.stringify(result,null,2));
