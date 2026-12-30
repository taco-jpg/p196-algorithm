"use strict";
return function checkHighSeventhFlats() {
 const out=[],div=n=>Math.floor(n/10);
 for(let t=13;t<=15;t++)for(let uf7=0;uf7<=1;uf7++){
  if(t<=14&&uf7!==1)continue;
  for(let c=0;c<=1;c++)for(let f=0;f<=1;f++)for(let h=0;h<=1;h++){
   const uf6=div(t+uf7),r3f=10%10+(10+div(11+uf6))%10;
   const r3s=(11+1)%10+(11+uf6)%10,r3t=(t+1)%10+(t+uf7)%10;
   const b=div(r3t+c),r2f=(r3f+1)%10+(r3f+div(r3s+b))%10;
   const r2s=(r3s+div(r3f+1))%10+(r3s+b)%10;
   const r2t=(r3t+div(r3s+div(r3f+1)))%10+(r3t+c)%10;
   const e=div(r2t+f),r1f=r2f%10+(r2f+div(r2s+e))%10;
   const r1s=(r2s+div(r2f))%10+(r2s+e)%10;
   const r1t=(r2t+div(r2s+div(r2f)))%10+(r2t+f)%10;
   const g=div(r1t+h),df=r1f%10+(r1f+div(r1s+g))%10;
   const ds=(r1s+div(r1f))%10+(r1s+g)%10;
   out.push({t,uf7,c,f,h,uf6,r3f,r3s,r3t,b,r2f,r2s,r2t,e,r1f,r1s,r1t,g,df,ds,pass:df===13&&ds>=15});
  }
 }
 return {status:"EXECUTED_JS_NOT_LEAN",rows:out,count:out.length,failures:out.filter(x=>!x.pass),qualification:"Only new four-flat scalar port. No earlier inverse/frontier rerun or actual orbit assertion."};
};