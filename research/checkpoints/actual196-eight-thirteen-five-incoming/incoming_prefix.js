function incomingPrefix(target) {
 const rows=[],counts={head_candidates:0,second_candidates:0,third_candidates:0};
 for(const g of [0,1])for(let x=0;x<=18;x++)for(let h1=0;h1<=1;h1++){
  const l1=Math.floor(x/10);
  if(Math.floor((x+h1)/10)!==g)continue;
  const y0=g===0?x%10+(x+h1)%10:x%10+1;
  if(y0!==target[0])continue; counts.head_candidates++;
  for(let y=0;y<=18;y++)for(let h2=0;h2<=1;h2++){
   if(Math.floor((y+h2)/10)!==h1)continue;
   const l2=Math.floor((y+l1)/10);
   const y1=g===0?(y+l1)%10+(y+h2)%10:(y+l1)%10+(x+h1)%10;
   if(y1!==target[1])continue; counts.second_candidates++;
   for(let z=0;z<=18;z++)for(let h3=0;h3<=1;h3++){
    counts.third_candidates++;
    if(Math.floor((z+h3)/10)!==h2)continue;
    const l3=Math.floor((z+l2)/10);
    const y2=g===0?(z+l2)%10+(z+h3)%10:(z+l2)%10+(y+h2)%10;
    if(y2===target[2])rows.push({growth:g,prefix:[x,y,z],low:[0,l1,l2,l3],high:[g,h1,h2,h3]});
   }
  }
 }
 return {target,rows,counts};
}
