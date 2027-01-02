function edge(Ppref,K=7){
const pow=n=>10n**BigInt(n),Rv=(v,n)=>n===0?0n:BigInt([...String(v).padStart(n,'0')].reverse().join(''));
let Pstr=Ppref+"0".repeat(20)+[...Ppref].reverse().join(''),P=BigInt(Pstr),m=Pstr.length+7,X=pow(m),b=X/10n+71n,V=674n*X/10000n+1000n*P+398n,B=b+V+1n;
let val=[X-B,V,b],init={g:0,top:0n,hi:val.map(a=>a/pow(m-K)),lo:val.map(a=>a%pow(K))},S=[init],stats=[];
const wanted=[0,0,0,0,1,2,3];
for(let t=0;t<wanted.length;t++){
 let N=new Map(),bad=0,wrong=0,ks=new Set();
 for(let s of S){
 let k=s.k??K;let g=s.g,k1=k-g;
 for(let mask=0;mask<8;mask++){
  let hi=[],lo=[],c=g?Rv(s.top,g):0n,P=pow(k1);
  for(let j=0;j<3;j++){
   let r=2-j;
   let h=s.hi[j]/pow(g)+Rv(s.lo[r],k)+BigInt((mask>>j)&1);
   let tlo=(s.lo[j]%P+pow(g)*Rv(s.hi[r]/pow(k-(k1-g)),k1-g)+c)%P;
   hi.push(h%P);lo.push(tlo);c=h/P;
  }
  let top=s.top+c,gn=top===0n?0:String(top).length;ks.add(gn);
  if(gn!==wanted[t]){wrong++;continue}
  if(gn===0&&hi[2]<pow(k1-1)){bad++;continue}
  let lead=(gn?String(top):"")+String(hi[2]).padStart(k1,"0"),tail=[...String(lo[0]).padStart(k1,"0")].reverse().join("");
  if(lead.slice(0,k1)===tail&&(gn!==0||(hi[2]===Rv(lo[0],k1)&&lo[2]===Rv(hi[0],k1)&&hi[1]===Rv(lo[1],k1))))bad++;
  let key=[top,...hi,...lo].join(","),u={g:gn,top,hi,lo,k:k1};N.set(key,u);
 }
 }
 S=[...N.values()];stats.push({t:t+1,n:S.length,wrong,bad,ks:[...ks]})
}
let res=new Map();for(let s of S){let x=(s.lo[0]%100n+s.lo[1]/10n%100n+s.lo[2]/100n%100n)%100n;res.set(Number(x),(res.get(Number(x))??0)+1)}
let heads=[...new Set(S.map(s=>{let a=String(s.top)+String(s.hi[2]).padStart(s.k,'0'),b=[...String(s.lo[0]).padStart(s.k,'0')].reverse().join('');return [0,1,2].map(i=>+a[i]+ +b[i]).join(',')}))];return {heads,stats,res:[...res.entries()].sort((a,b)=>a[0]-b[0]),states:S.length}}

const assert=require('node:assert/strict');
const z=edge("44444");assert.deepEqual(z.heads,["1,3,5"]);assert.deepEqual(z.res,[[29,48]]);assert.equal(z.states,48);assert.deepEqual(z.stats.map(v=>v.n),[8,64,512,4096,32768,4050,48]);assert.ok(z.stats.every(v=>v.bad===0&&v.wrong===0));
let cases=0;
const p=n=>10n**BigInt(n),rev=n=>BigInt([...String(n)].reverse().join(''));
for(let mid of ["","0","4","9","090","494","123321","987789","01234567899876543210","4".repeat(60),"0".repeat(101)]){
 let Pstr="44444"+mid+"44444",P=BigInt(Pstr),m=Pstr.length+7,X=p(m),Y=10n*X,b=X/10n+71n,V=674n*X/10000n+1000n*P+398n,B=b+V+1n,N=(X-1n)*(b*X+B),M=N,cal="";
 assert.equal(Pstr,[...Pstr].reverse().join(""));
 for(let t=0;t<=7;t++){
  assert.notEqual(M,rev(M));if(t===1){assert.equal(M%(Y-1n),0n);assert.equal(M%(X-1n),99n*X/1000n);}
  if(t===7){let a=M/(Y*Y),b=M/Y%Y,c=M%Y;assert.equal((a+b+c)%100n,29n);let s=String(M);assert.deepEqual([0,1,2].map(i=>+s[i]+ +s.at(-1-i)),[1,3,5]);assert.notEqual(M%(Y-1n),0n);break}
  let M1=M+rev(M);cal+=String(String(M1).length-String(M).length);M=M1;
 }
 assert.equal(cal,"0000111");assert.equal(N%(Y-1n),594034n*X/100000n-430n-900n*P);cases++;
}
console.log(JSON.stringify({edge:z,cases,actualClocks:7*cases,safeRows:8*cases}));
