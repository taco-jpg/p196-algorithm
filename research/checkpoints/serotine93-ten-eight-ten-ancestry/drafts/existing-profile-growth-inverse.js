function digits(n){return [...String(n)].reverse().map(Number);}
function pairs(n){const d=digits(n);return d.map((x,i)=>x+d[d.length-1-i]);}
function transform(a){let c=0;const d=[];for(const x of a){d.push((x+c)%10);c=Math.floor((x+c)/10);}if(c)d.push(c);return {growth:c,word:d.map((x,i)=>x+d[d.length-1-i]),value:d.reduceRight((n,x)=>n*10n+BigInt(x),0n)};}
function inverseGrowthWord(target){
 const L=target.length-1,half=Math.ceil(L/2),out=[];
 function visit(i,a,c,h){
  if(i===half){
   const full=a.concat((L%2?a.slice(0,-1):a).slice().reverse());
   if(L%2&&a[a.length-1]%2)return;
   const t=transform(full);
   if(t.growth!==1||JSON.stringify(t.word)!==JSON.stringify(target))return;
   const key=full.join(",");if(out.some(x=>x.key===key))return;
   out.push({key,source:full,outputValue:String(t.value),outputMod11:Number(t.value%11n),half});
   return;
  }
  for(let x=0;x<=18;x++)for(let nh=0;nh<=1;nh++){
   if(Math.floor((x+nh)/10)!==h[i])continue;
   const v=i===0?x%10+1:(x+c[i])%10+(a[i-1]+h[i])%10;
   if(v!==target[i])continue;
   visit(i+1,a.concat(x),c.concat(Math.floor((x+c[i])/10)),h.concat(nh));
  }
 }
 visit(0,[],[0],[1]);
 return {sourceWidth:L,target,candidates:out};
}
return {scope:"Exact growing paired-word inverse of two existing accepted/pending control profiles, no seed census.",cases:["255447734542","2554347524542"].map(n=>({oldCanonicalValue:n,...inverseGrowthWord(pairs(n))}))};