function diagnoseElevenThirdAffine() {
  let assignments=0, antecedents=0; const accepted=[], failures=[];
  for(let y=0;y<=18;y++) for(let u=0;u<=1;u++) for(let v=0;v<=1;v++) for(let t=0;t<=1;t++) {
    assignments++;
    const antecedent=v===Math.floor((y+t)/10) && ((y+u)%10+(8+9*u+v)%10===11);
    if(!antecedent)continue;
    antecedents++;const row={y,u,v,t,conclusion:y===3+9*v};
    accepted.push(row);if(!row.conclusion)failures.push(row);
  }
  return {schema:"p196-new-scalar-diagnostic-v1",scope:"eleven_third_affine only; accepted nine_second_cases is reused without enumeration",assignments,antecedents,accepted,failures,proves_actual196_occurrence:false,native_lean_verified:false};
}
