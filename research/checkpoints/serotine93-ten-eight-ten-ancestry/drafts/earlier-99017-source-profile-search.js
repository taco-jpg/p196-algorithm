const result = (function () {
function wordStep(q) {
 const L=q.length,c=[0];for(let i=0;i<L;i++)c.push(Math.floor((q[i]+c[i])/10));
 const d=q.map((v,i)=>(v+c[i])%10);if(c[L])d.push(c[L]);
 return {word:q,carries:c,growth:c[L],digits:d,palindrome:d.every((v,i)=>v===d[d.length-1-i]),next:d.map((v,i)=>v+d[d.length-1-i])};
}
function canonicalSeed(q) {
 const L=q.length,m=Math.floor(L/2);let dp=new Map([[0,[]]]);
 for(let i=0;i<m;i++){
  const nd=new Map(),sgn=i%2?-1:1,other=(L-1-i)%2?-1:1;
  for(const [r,ds] of dp)for(let a=Math.max(0,q[i]-9);a<=Math.min(9,q[i]);a++){
   const b=q[i]-a;if(i===0&&b===0)continue;
   const nr=((r+sgn*a+other*b)%11+11)%11;
   if(!nd.has(nr))nd.set(nr,ds.concat([[a,b]]));
  }dp=nd;
 }
 const mid=L%2?q[m]/2:0,sgn=m%2?-1:1;
 const goal=L%2?(((-sgn*mid)%11)+11)%11:0,ds=dp.get(goal);
 if(!ds)return null;
 const d=Array(L).fill(0);ds.forEach(([a,b],i)=>{d[i]=a;d[L-1-i]=b;});if(L%2)d[m]=mid;
 return BigInt(d.slice().reverse().join(""));
}
const reports=[],hits=[];
for(let L=9;L<=15&&hits.length===0;L++){
 const half=Math.ceil(L/2),free=half-4,radices=Array(free).fill(19);if(L%2)radices[free-1]=10;
 let count=radices.reduce((a,b)=>a*b,1),filtered=0;
 for(let k=0;k<count;k++){
  let z=k,h=[1,2,7,11];for(let j=0;j<free;j++){let v=z%radices[j];z=Math.floor(z/radices[j]);if(L%2&&j===free-1)v*=2;h.push(v);}
  let q=Array.from({length:L},(_,i)=>h[Math.min(i,L-1-i)]);
  if(q.reduce((a,b)=>a+b,0)%6===0)continue;
  const rows=[];let current=q;
  for(let t=0;t<10;t++){const r=wordStep(current);rows.push(r);current=r.next;}
  if(rows.some((r,t)=>r.growth!==[0,0,0,0,1,1,1,0,0,0][t]))continue;
  const S=rows[3];if(S.word.slice(0,4).join(",")!=="9,9,0,17"||S.carries[L-3]!==1||S.carries[L-4]!==1)continue;
  if(rows.slice(0,9).some(r=>r.palindrome)||!rows[9].palindrome)continue;
  filtered++;
  const n=canonicalSeed(q);if(n===null)continue;
  const rev=x=>BigInt(x.toString().split("").reverse().join(""));
  let x=n;const trace=[String(x)];for(let t=0;t<10;t++){x+=rev(x);trace.push(String(x));}
  if(n%11n!==0n||n%3n===0n||trace.findIndex(v=>v===v.split("").reverse().join(""))!==10)throw Error("Physical realization mismatch");
  hits.push({L,sourceWord:q,seed:String(n),mod11:Number(n%11n),mod3:Number(n%3n),trace,rows});break;
 }
 reports.push({L,profiles:count,fullClockFirstHitCandidates:filtered,found:hits.length});
}
return {status:"UNVERIFIED_EXACT_COLUMN_PROFILE_EXPERIMENT",scope:"Only source paired prefix(1,2,7,11), widths9..15, full clock0000111000, exact99017 cuts, first palindrome10, seed mod11=0 and mod3 nonzero.",reports,hits};
})();
console.log(JSON.stringify(result, null, 2));
