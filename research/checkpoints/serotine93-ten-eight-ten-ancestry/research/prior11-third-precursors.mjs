function enumeratePrior11ThirdPrecursors() {
 const rows=[],triples=[];
 for(let f2=0;f2<=18;f2++)for(let u=0;u<=1;u++){
  const r2=(f2+1)%10+(18+Math.floor((f2+u)/10))%10;
  for(let v=0;v<=1;v++){
   const g2=(r2+1)%10+(18+Math.floor((r2+v)/10))%10;
   if(![8,9,15,16,17,18].includes(g2))continue;
   rows.push({f2,carry_f:u,r2,carry_r:v,g2});
   if(!triples.some(t=>t[0]===f2&&t[1]===r2&&t[2]===g2))triples.push([f2,r2,g2]);
  }
 }
 triples.sort((a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2]);
 return {rows,triples};
}
