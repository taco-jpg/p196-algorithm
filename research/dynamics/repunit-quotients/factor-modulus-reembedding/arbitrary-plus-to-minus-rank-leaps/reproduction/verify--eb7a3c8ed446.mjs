console.log(JSON.stringify((()=>{
 const rev=(n,m=String(n).length)=>BigInt(String(n).padStart(m,'0').split('').reverse().join(''));
 let checks=[],seed=1943;
 function rnd(n){seed=(seed*1664525+1013904223)>>>0;return seed%n}
 for(let k of [2,3,4,5,8,13])for(let r of [2*k+1,3*k+2,5*k+3,100]){
  if(r<2*k+1)continue;
  let s=String(1+rnd(8))+Array.from({length:k-2},()=>String(rnd(10))).join('')+String(rnd(9));
  if(s===s.split('').reverse().join(''))s=s.slice(0,-1)+String((Number(s.at(-1))+1)%9);
  let B=BigInt(s),Q=10n**BigInt(k),P=10n**BigInt(r)-1n,C=Q-1n-rev(B,k),A=B*10n**BigInt(r)+(10n**BigInt(r)-Q)+C,N=(Q+1n)*A,U=Q*Q+9n*Q/10n+1n,V=P*U;
  if(B===rev(B,k)||A+rev(A)!==(Q+1n)*P||N+rev(N)!==V||N%P===0n||V%P||N===rev(N)||V===rev(V)||String(N).length!==r+2*k||String(V).length!==r+2*k+1)throw Error("literal");
  let digs=String(A).split('').reverse().map(Number),carry=0,word="";
  for(let i=0;i<r+2*k;i++){carry=( (digs[i]||0)+(digs[i-k]||0)+carry )/10|0;word+=String(carry)}
  if(carry||word!=="0".repeat(k)+"1".repeat(r)+"0".repeat(k))throw Error("physical carry");
  checks.push({k,r,B:s,C:String(C).padStart(k,'0'),sourceWidth:String(N).length,targetWidth:String(V).length,sourceRem:String(N%P),U:String(U)});
 }
 let follow=[];for(let k of [3,4,7,13]){let Q=10n**BigInt(k),r=2*k+1,P=10n**BigInt(r)-1n,Us=[Q*Q+9n*Q/10n+1n,11n*Q*Q-891n*Q/10n,11n*Q*Q+1089n*Q/10n+99n,22n*Q*Q-8712n*Q/10n+88n];
 for(let i=0;i<3;i++)if(P*Us[i]+rev(P*Us[i])!==P*Us[i+1]||P*Us[i]===rev(P*Us[i]))throw Error("follow");
 if(P*Us[3]===rev(P*Us[3]))throw Error('endpoint palindrome');follow.push({k,r,U:Us.map(String),widths:Us.map(x=>String(P*x).length)});
 }
 return{checks,follow};
})(),null,2));
