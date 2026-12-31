"use strict";
function grows(y){
 let rows=[{p:[y[0]+9],low:[0,1],far:[1]}];
 for(let i=1;i<y.length;i++){
  const next=[];
  for(const z of rows)for(let hi=0;hi<2;hi++){
   if(i>1&&hi!==z.far.at(-1))continue;
   for(let x=0;x<=18;x++)for(let f=0;f<2;f++){
    if(hi!==Math.floor((x+f)/10))continue;
    if(y[i]!==((x+z.low.at(-1))%10)+((z.p.at(-1)+hi)%10))continue;
    const far=i===1?[1,hi,f]:[...z.far,f];
    next.push({p:[...z.p,x],low:[...z.low,Math.floor((x+z.low.at(-1))/10)],far});
   }
  }
  rows=next;
 }
 return rows;
}
const targets=[[5,9,10,15,4],[2,9,15,7,2],[2,9,15,7,4],[1,4,17],[2,14],[1,7,7,8,10,14],[1,7,7,8,10,15]];
const rows=targets.map(target=>({target,growing: grows(target)}));
if(rows.some(r=>r.growing.length))throw Error("claimed G obstruction not exact");
return {status:"PASS_SEVEN_FRESH_GROWING_NECESSARY_CHECKS",rows,failed:0,
 qualification:"New fixed local equations only; actual incoming-mode use still requires canonical actual-row APIs. No inverse graph/orbit or Lean execution."};
