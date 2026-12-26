function newThirdCellDiagnostic() {
  let assignments=0; const antecedents=[]; const failures=[];
  for(let x=0;x<=18;x++) for(let l=0;l<=1;l++) for(let h=0;h<=1;h++) for(let b=0;b<=1;b++) {
    assignments++;
    const premise=l===Math.floor((x+1)/10) &&
      Math.floor((x+h)/10)===0 && (x+1)%10+9===9+5*b;
    if(!premise) continue;
    const row={x,l,h,b};
    antecedents.push(row);
    if(!(x===Math.max(0,9-5*b) && l===Math.max(0,1-b) && h<=b)) failures.push(row);
  }
  return {schema:"p196-new-third-cell-diagnostic-v1",scope:"Only growing_seven_six_nine_third; no prior helper, actual orbit, compiler, or proof run.",
    assignments,antecedent_count:antecedents.length,antecedents,failures,passed:failures.length===0};
}
