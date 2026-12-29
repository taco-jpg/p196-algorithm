"use strict";
function checkGrowingComplementCells() {
 const failures=[], rows=[]; let assignments=0, eligible=0;
 const second=[];
 for(let x=0;x<=18;x++) for(let u=0;u<=1;u++) {
   assignments++;
   if(Math.floor((x+u)/10)!==1 || x%10+(9+u)%10!==2) continue;
   eligible++; second.push({x,u});
   if(x!==12||u!==1) failures.push({cell:"second",x,u});
 }
 rows.push({cell:"second",satisfiers:second});
 const third=[];
 for(let x=0;x<=18;x++) for(let b=0;b<=1;b++) for(let v=0;v<=1;v++) {
   assignments++;
   if(Math.floor((x+v)/10)!==1 || (x+1)%10+3!==7+9*b) continue;
   eligible++; third.push({x,b,v});
   if(b!==0||x!==13) failures.push({cell:"third-after-forced-second",x,b,v});
 }
 rows.push({cell:"third-after-forced-second",satisfiers:third});
 return {schema:"p196-ten-two-growing-complement-new-cells-v1",assignments,eligible,failures,rows,qualification:"New finite scalar implications only. Not a Lean proof, orbit computation, inherited proof replay or invariant-closure check."};
}
module.exports={checkGrowingComplementCells};
