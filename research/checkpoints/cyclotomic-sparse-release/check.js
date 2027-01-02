const R=n=>BigInt([...String(n)].reverse().join(""));
const f=n=>n+R(n), ok=b=>{if(!b)throw Error("failed")};
let count=0,rows=0;
for(let a=1n;a<=25n;a++){
 const T=10n**a,M=T**3n-1n,S=11n*T*M,N1=(T*T-1n)*(T*T+T+1n);
 ok(f(T*M)===N1&&T*M!==R(T*M));
 ok(String(T*M).length===Number(4n*a)&&String(S).length===Number(4n*a+2n)&&S!==R(S));
 for(let d=1n;d<=9n;d++){
  const N=(T*T-1n)*(T*T+d*T+1n);
  ok(f(N)===S&&N!==R(N)&&String(N).length===Number(4n*a+1n));
  if(d===2n)ok(N===(T-1n)*(T+1n)**3n);
  if(a>=3n)ok(S%(T*T-1n)!==0n);
  count++;rows++;
 }
 if(a>=3n&&a%2n===1n){
   const x="90".repeat(Number((a-1n)/2n))+"9".repeat(Number(a)),p=BigInt(x+"9"+[...x].reverse().join(""));
   ok(p===R(p)&&11n*p===N1&&f(10n*p)===N1&&10n*p!==R(10n*p));
   ok(String(10n*p).length===Number(4n*a));rows++;
 }
 rows+=2;
}
console.log("PASS "+ count+" coefficient cases; "+rows+" literal rows");
