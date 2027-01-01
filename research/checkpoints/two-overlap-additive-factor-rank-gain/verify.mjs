console.log(JSON.stringify((()=>{
 const rev=n=>BigInt(String(n).split("").reverse().join(""));
 let checks=[];
 for(let [t,m,d] of [[2,2,2],[2,8,7],[3,4,3],[3,6,6],[5,2,4],[7,4,5],[10,6,2]]){
  let k=m*t,T=10n**BigInt(t),M=T**BigInt(m)-1n,M2=T**BigInt(m+1)-1n,R=M2/(T-1n),B=R+T**BigInt(m/2),A=10n*BigInt(d)*R+11n*B,N=M*A,U=11n*10n**BigInt(k+1-t)+9n*BigInt(d)*M/(T-1n),V=M2*U;
  const a=String(A),w=String(N),z=String(V);
  if(A-rev(A)!==9n*BigInt(d)*R||N+rev(N)!==V||N%M2===0n||V%M2||w.length!=2*k+2||z.length!=2*k+3||N===rev(N)||V===rev(V)||w[0]!=String(d+1)||w.at(-1)!=="9"||z[0]!=="1"||z.at(-1)!=String(d))throw Error("literal");
  let dig=[...a].reverse().map(Number),borrow=0,bs="";
  for(let i=0;i<2*k+2;i++){borrow=+((dig[i-k]||0)-(dig[i]||0)-borrow<0);if(i<2*k+1)bs+=String(borrow)}
  if(borrow||bs!=="1".repeat(k+t)+"0".repeat(k+1-t))throw Error("borrow");
  checks.push({t,m,d,k,sourceWidth:w.length,targetWidth:z.length,sourceRemainder:(N%M2).toString(),targetQuotient:String(U),rankGain:t});
 }
 let t2=[];for(let m of [2,4,7])for(let d=2;d<=7;d++){let T=100n,k=2*m,K=k+2,M=10n**BigInt(K)-1n,U=11n*10n**BigInt(k-1)+9n*BigInt(d)*(T**BigInt(m)-1n)/(T-1n),V=(100n*BigInt(d)+210n)*T**BigInt(m-1)-BigInt(d+1);if(M*U+rev(M*U)!==M*V)throw Error("t2 sparse collapse");t2.push({m,d,width:String(V).length})}
 return{checks,t2};
})(),null,2));
