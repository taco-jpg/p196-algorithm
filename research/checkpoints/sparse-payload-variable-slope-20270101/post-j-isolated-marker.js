// Exact integer regression; not a Lean proof.
function verify(){
 const rev=n=>BigInt(n.toString().split('').reverse().join('')),step=n=>n+rev(n);
 const coeff=[[160,-97,31,5],[660,33,341,-44],[1320,-924,671,22],[3520,836,7381,-847],[7040,-8327,13761,-594],[130900,-176539,175230,-12870]];
 const evalP=(a,Q)=>a.reduce((v,x)=>v*Q+BigInt(x),0n);
 const raw=n=>{let d=[...n.toString()].reverse().map(Number);return d.map((x,i)=>x+d[d.length-1-i])};
 const assert=(p,msg)=>{if(!p)throw Error(msg)};
 function count(q,f){
  const w=q.length,k=(w-1)%f,r=Math.ceil(w/f),F=Array(f).fill(0);
  if(r>4)throw Error("outside scope");
  for(let i=0;i<w;i++)F[i%f]+=q[i];
  const U=F.map(x=>Math.ceil(x/10)),V=F.map((x,j)=>10*U[j]-x);
  if(V.some(x=>x<2||x>2*r)||U.some(x=>x<2||x>2*r)||9*U.reduce((a,b)=>a+b,0)!==q.reduce((a,b)=>a+b,0))return 0n;
  let total=0n;const g=f%2?1:2;
  for(let a=1;a<=r;a++)for(let b=1;b<=(g===2?r:1);b++){
   let c=Array(f).fill(null),ok=true;
   for(let j0=0;j0<g;j0++){
    let j=j0;c[j]=j0?b:a;
    while(true){let jp=(j+2)%f,x=c[j]+U[jp]-V[(j+1)%f];if(x<1||x>r){ok=false;break}if(c[jp]!==null){if(c[jp]!==x)ok=false;break}c[jp]=x;j=jp;}
   }
   if(!ok||c.some((x,j)=>x+c[(k-j+f)%f]!==U[j]))continue;
   let t=c.map((x,j)=>10*x-c[(j+f-1)%f]),ways=1n;
   const opts=i=>{let h=w-1-i,lo=Math.max(0,q[i]-9,i===w-1?1:0),hi=Math.min(9,q[i]-(h===w-1?1:0));return Array.from({length:Math.max(0,hi-lo+1)},(_,z)=>lo+z)};
   for(let j=0;j<f;j++){
    let jj=(k-j+f)%f;if(j>jj)continue;
    if(t[j]+t[jj]!==F[j]){ways=0n;break}
    if(j===jj){
     for(let i=j;i<w;i+=f){let h=w-1-i;if(i<h)ways*=BigInt(opts(i).length);else if(i===h&&q[i]%2)ways=0n;}
    }else{
     let dp=[1n];for(let i=j;i<w;i+=f){let z=opts(i),nd=Array(dp.length+9).fill(0n);for(let l=0;l<dp.length;l++)for(let x of z)nd[l+x]+=dp[l];dp=nd;}
     ways*=dp[t[j]]??0n;
    }
   }
   total+=ways;
  }
  return total;
 }
 let cases=0,rankChecks=0;
 for(let e=10;e<=200;e+=2){
  let Q=10n**BigInt(e),ns=coeff.map((a,i)=>evalP(a,Q)/(i===5?10n:1n));
  for(let t=0;t<5;t++){
   let n=ns[t],q=raw(n);
   assert(step(n)===ns[t+1],`step ${e} ${t}`);
   assert(n!==rev(n)&&ns[t+1]!==rev(ns[t+1]),`pal ${e} ${t}`);
   assert(q.some(x=>x%2),`odd raw ${e} ${t}`);
   let mass=q.reduce((a,b)=>a+b,0)/18;
   assert(mass===[e+1,e+2,e+2,e+3,2*e][t],"mass");
   let fExpected=[2304n*10n**BigInt(e/2-1),1344n*10n**BigInt(e/2-1),2100n*10n**BigInt(e/2-2),0n,0n][t];
   assert(count(q,e)===fExpected,`fiber ${e} ${t} ${count(q,e)} ${fExpected}`);
   for(let f=e+1;f<=mass;f++){assert(count(q,f)===0n,`higher rank ${e} ${t} ${f}`);rankChecks++}
   if(t===4){
    const expect=[13,0,7,...Array(e-3).fill(18),1,12,14,6,1,...Array(e-6).fill(0),1,6,14,12,1,...Array(e-3).fill(18),7,0,13];
    assert(JSON.stringify(q)===JSON.stringify(expect),"exact plateau");
    for(let f=e+5;f<=Math.floor(q.length/2);f++){let F=0;for(let i=e;i<q.length;i+=f)F+=q[i];assert(F===19,"isolated marker")}
   }
   cases++;
  }
 }
 return {cases,rankChecks,evenRanks:96};
}
console.log(verify());
