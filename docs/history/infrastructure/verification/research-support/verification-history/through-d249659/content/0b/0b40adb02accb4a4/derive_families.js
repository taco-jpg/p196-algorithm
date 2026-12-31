"use strict";
return function deriveFamilies(){
 const profiles=[],families=new Map();
 for(let h=0;h<2;h++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)
 for(let c=0;c<2;c++)for(let r=0;r<2;r++)for(let k=0;k<2;k++){
  const D=7+2*h+9*r;
  if(c+h>1+r||k+h>1+r||Math.floor((D+k)/10)!==r)continue;
  for(let sixth=0;sixth<=18;sixth++)for(let nextFar=0;nextFar<2;nextFar++){
   if(Math.floor((sixth+nextFar)/10)!==k)continue;
   const y6=(sixth+r)%10+(D+k)%10;
   if(y6<9)continue;
   const row={h,a,b,c,r,k,sixth,nextFar,y6,z:[11,5+9*a,2+9*b,3+9*c,D,sixth]};
   profiles.push(row);
   const key=[h,a,b,c,r].join(",");
   if(!families.has(key))families.set(key,{h,a,b,c,r,sixths:[],prefixes:[]});
   const f=families.get(key);if(!f.sixths.includes(sixth)){f.sixths.push(sixth);f.prefixes.push(row.z);}
  }
 }
 return {schema:"p196.010011.coupled-sixth.scalar-families.v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN",profiles,families:[...families.values()],qualification:"Derived from exact pending010/011 SAME Y/Z history plus physical Y farcarry5=1. Y sixth>=9. The coupled emission and the actual next reflected bit are retained. All a bits included here; only the separately justified late102 caller may select a0. No actual occurrence or exclusion is inferred."};
};