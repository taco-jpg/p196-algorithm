"use strict";
function checkNewFourthCell(){
  let assignments=0;const eligible=[];const counterexamples=[];
  for(let x=0;x<=18;x++)for(let v=0;v<=1;v++)for(let w=0;w<=1;w++)for(let t=0;t<=1;t++){
    assignments++;
    if(w!==Math.floor((x+t)/10)||15!==(x+v)%10+(5+9*v+w)%10)continue;
    const row={x,v,w,t,low_fourth:Math.floor((x+v)/10)};
    eligible.push(row);
    if(!(x===9&&v===0&&w===1&&t===1&&row.low_fourth===0))counterexamples.push(row);
  }
  return {scope:"new growing fourth-cell implication only",assignments,eligible_count:eligible.length,eligible,counterexamples,passed:counterexamples.length===0};
}
module.exports={checkNewFourthCell};
