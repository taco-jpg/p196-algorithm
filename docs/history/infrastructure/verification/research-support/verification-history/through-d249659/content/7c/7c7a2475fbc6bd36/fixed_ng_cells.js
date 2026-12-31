function classifyNoGrowth(head) {
 let rows=[{source:[],low:[0],far:[0]}];
 for(const out of head){
  const next=[];
  for(const row of rows)for(let x=0;x<=18;x++)for(let z=0;z<2;z++){
   const l=row.low.at(-1),h=row.far.at(-1);
   if(Math.floor((x+z)/10)!==h)continue;
   if((x+l)%10+(x+z)%10!==out)continue;
   next.push({source:[...row.source,x],low:[...row.low,Math.floor((x+l)/10)],far:[...row.far,z]});
  }
  rows=next;
 }
 return rows;
}
const heads=[
 [14,16,13,9],
 [16,10,5,4],[16,10,5,13],[16,10,5,9],[16,10,5,18],
 [8,5,2,12],[8,5,2,16],[8,5,2,14],[8,5,2,18],
 [4,2,11,5],[4,2,11,7],[4,2,11,6],[4,2,11,8],
 [2,1,5,12],[2,1,5,13],[2,1,5,14],[2,1,5,16]
];
return {schema:"p196-b8-fixed-new-nongrowing-cells-v1",scope:"Fixed named heads only; no orbit or closure computation; no actual occurrence claim.",rows:heads.map(head=>({head,profiles:classifyNoGrowth(head)}))};