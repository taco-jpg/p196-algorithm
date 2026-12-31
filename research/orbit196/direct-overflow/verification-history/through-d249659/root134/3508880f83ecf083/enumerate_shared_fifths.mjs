export function enumerateSharedFifths() {
 const rows=[];
 // Enumerate the middle coefficient first and derive its far carry.
 // No result inequality or source-balance conclusion is used as a filter.
 for(let v=0;v<=18;v++)for(let g=0;g<=1;g++){
  const f=Math.floor((v+g)/10),u=v%10+4+f;
  if(f>1||u<9||u>18)continue;
  for(let b=0;b<=1;b++)for(let h=0;h<=1;h++){
   if(Math.floor((3+9*b+h)/10)!==b)continue;
   for(let w=0;w<=18;w++)for(let z=0;z<=1;z++){
    if(Math.floor((w+z)/10)!==h)continue;
    if((w+b)%10+(3+9*b+h)%10!==v)continue;
    rows.push({b,h,f,g,z,w,v,u});
   }
  }
 }
 return rows;
}
