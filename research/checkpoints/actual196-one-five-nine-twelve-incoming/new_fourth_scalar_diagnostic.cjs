"use strict";
function newFourthTwelveDiagnostic() {
  const rows=[];let assignments=0;const failures=[];
  for(let x=0;x<=18;x++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)for(let t=0;t<=1;t++){
    assignments++;
    if(c!==Math.floor((x+t)/10)||12!==(x+b)%10+(5+9*b+c)%10)continue;
    const row={x,b,c,t};rows.push(row);
    if(x!==7+9*c||Math.floor((x+b)/10)!==c)failures.push(row);
  }
  return {schema:"p196-bounded-new-scalar-diagnostic-v1",scope:"one_five_nine_twelve_fourth_scalar",assignments,eligible:rows.length,rows,failures,old_diagnostics_replayed:false,native_execution:false,proof_authority:false};
}
module.exports={newFourthTwelveDiagnostic};
