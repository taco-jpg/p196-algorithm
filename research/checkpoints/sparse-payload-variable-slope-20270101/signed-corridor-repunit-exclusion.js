// Independent literal BigInt regression, not an all-time proof.
// Run with node; previously evaluated in exact BigInt JS isolate.
let rows=0,divs=0,adj=0;
let rev=n=>BigInt([...String(n)].reverse().join(""));
let ds=n=>[...String(n)].reduce((a,x)=>a+Number(x),0);
for(let e=4;e<=200;e+=2){
 const Q=10n**BigInt(e),R=Q-1n,D=R/99n;
 const N=(10n*D+1n)*(10n*Q+1n)*R;
 const T=R*(120n*Q**2n+101n*Q+10n)/11n;
 const P=[
  20n*Q**3n+80n*Q**2n+8n*Q-9n,
  40n*Q**3n+50n*Q**2n+16n*Q-7n,
  80n*Q**3n+Q**2n+21n*Q-3n,
  160n*Q**3n-97n*Q**2n+31n*Q+5n
 ];
 const orbit=[N,T,...P];
 for(let i=0;i<orbit.length-1;i++)
  if(orbit[i]+rev(orbit[i])!==orbit[i+1])throw Error("physical step "+e);
 if(P.some(n=>ds(n)!==9*(e+1)))throw Error("digit mass "+e);
 for(let f=1;f<=3*e+3;f++){
  const rf=10n**BigInt(f)-1n;
  const bits=P.map(n=>n%rf===0n);
  for(let i=0;i<4;i++){
   if(!bits[i])continue;
   divs++;
   if(f>=3)throw Error("unexpected actual divisor: "+e+" "+f+" "+i);
  }
  if(f>=3)adj++;
 }
 rows++;
}
console.log(JSON.stringify({evenRanks:rows,actualDivisibilityHits:divs,higherRanksChecked:adj,allPassed:true}));
