"use strict";
function checkBCompressedInvariant12(rows) {
 const grammar=[[[4,1]],[[9,1],[14,2]],[[14,3]],[[4,0],[9,3]]],reflect=[0,3,2,1];
 const key=r=>r.join(","),allowed=new Set(rows.map(key)),failures=[],terminals=[],transitions=[];
 let reconstructed=0,checked=0;
 for(let rowId=0;rowId<rows.length;rowId++){
  const [D,E,olFixed,nl,nh,g]=rows[rowId];
  for(let l=0;l<=1;l++)for(let h=0;h<=1;h++)
   for(let ol=olFixed;ol<=olFixed;ol++)for(let oh=0;oh<=1;oh++){
    const pd=D-l+h,od=E-ol+oh;
    if(pd<0||pd>9||od<0||od>9)continue;
    reconstructed++;
    if(l===h){const z=2*pd;if(Math.floor((z+ol)/10)===oh){
      const w=(z+ol)%10+od;
      for(let c=0;c<=1;c++)if(Math.floor((w+c)/10)===nh&&Math.floor((w+nl)/10)===c){
       const out=(w+nl)%10+(w+c)%10;
       for(const [a,t]of grammar[g])if(a===out&&t===reflect[t])terminals.push({rowId,l,h,ol,oh,pd,od,z,w,c,out,t});
      }
    }}
    for(let a=0;a<=18;a++)for(let b=0;b<=1;b++){
      if(Math.floor((a+b)/10)!==h)continue;
      const x=(a+l)%10+pd,pl=Math.floor((a+l)/10),ph=b,nd=(a+b)%10;
      for(let c=0;c<=1;c++){
        if(Math.floor((x+c)/10)!==oh)continue;
        const y=(x+ol)%10+od,oln=Math.floor((x+ol)/10),ohn=c,odn=(x+c)%10;
        for(let e=0;e<=1;e++){
          if(Math.floor((y+e)/10)!==nh)continue;
          const out=(y+nl)%10+(y+e)%10,nln=Math.floor((y+nl)/10);
          for(const [v,t]of grammar[g])if(v===out){
            const row=[nd+pl-ph,odn+oln-ohn,oln,nln,e,t];
            checked++;transitions.push([rowId,rows.findIndex(u=>key(u)===key(row))]);
            if(!allowed.has(key(row)))failures.push({rowId,source:[l,h,pd,ol,oh,od,nl,nh,g],input:a,ports:[b,c,e],outputs:[x,y,out],row});
          }
        }
      }
    }
   }
 }
 return {rows,reconstructed,checked,failures,terminals,transitionPairs:[...new Set(transitions.map(t=>t.join(",")))].map(t=>t.split(",").map(Number))};
}
const rows = [[8,7,0,0,1,2],[1,-1,0,1,0,3],[8,-1,0,1,0,3],[-1,2,1,0,1,0],[3,2,1,0,1,0],[6,5,1,0,0,3],[3,10,1,0,1,3],[1,4,0,1,1,3],[6,10,1,0,1,3],[10,2,0,1,0,0],[6,7,0,1,1,0],[7,4,1,1,1,1]];
console.log(JSON.stringify(checkBCompressedInvariant12(rows), null, 2));
