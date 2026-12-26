function checkNewFourteenWrap() {
  let assignments=0,antecedents=0;const witnesses=[],failures=[];
  for(let x=0;x<=18;x++)for(let l=0;l<=1;l++)for(let a=0;a<=1;a++)
    for(let h=0;h<=1;h++)for(let j=0;j<=1;j++) {
      assignments++;
      if(l===Math.floor((x+a)/10)&&h===Math.floor((x+j)/10)&&
         (x+a)%10+(4+9*a+h)%10===14) {
        antecedents++;
        const pass=a===0&&x===9&&l===0&&h===1&&j===1;
        const witness={x,l,a,h,j,pass};witnesses.push(witness);
        if(!pass)failures.push(witness);
      }
    }
  return {schema:"p196-new-scalar-diagnostic-v1",name:"growing_four_thirteen_fourteen",
    executions:1,assignments,antecedents,failures:failures.length,witnesses,
    scope:"Only the new output14 scalar; accepted ng_0_1_9 and growing_five_nine_third are not re-enumerated.",
    old_scalar_diagnostics_reexecuted:false,native_execution:false,proof_or_orbit_census:false};
}
