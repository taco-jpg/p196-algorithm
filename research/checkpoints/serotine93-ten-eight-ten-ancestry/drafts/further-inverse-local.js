const targets=[[4,14,9,18],[4,9,10,8]];
function inverseProfiles(target){
 const out=[],stageCounts=[0,0,0,0];
 for(let growth=0;growth<=1;growth++){
  function visit(i,a,c,h){
   if(i===4){out.push({growth,source:a,forward:c,reflected:h});return;}
   for(let x=0;x<=18;x++)for(let nextH=0;nextH<=1;nextH++){
    if(Math.floor((x+nextH)/10)!==h[i])continue;
    const q=growth===0?(x+c[i])%10+(x+nextH)%10:i===0?x%10+1:(x+c[i])%10+(a[i-1]+h[i])%10;
    if(q!==target[i])continue;
    stageCounts[i]++;
    visit(i+1,a.concat(x),c.concat(Math.floor((x+c[i])/10)),h.concat(nextH));
   }
  }
  visit(0,[],[0],[growth]);
 }
 return {target,stageCounts,profiles:out};
}
const results=targets.map(inverseProfiles);
return {scope:"All local 4-column coefficient/carry tuples with coefficients0..18 and carries0..1; no seed enumeration, no width realizability assertion, no Lean acceptance.",results};