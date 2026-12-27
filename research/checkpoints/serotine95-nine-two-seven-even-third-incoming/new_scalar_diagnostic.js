function runNineEvenThirdNewScalarDiagnostic() {
  let assignments=0, antecedents=0; const failures=[], accepted=[];
  for(let b=0;b<=1;b++) for(let c=0;c<=1;c++)
    for(let x=0;x<=18;x++) for(let a=0;a<=1;a++) for(let z=0;z<=1;z++){
      assignments++;
      const y=2+10*(1-b)+4*c;
      const premise=a===Math.floor((x+1)/10)&&b===Math.floor((x+z)/10)&&y+10*(a+b)===2*x+1+z;
      if(premise){antecedents++;const row={b,c,x,a,z,y};accepted.push(row);
        if(!(x===5+5*b+2*c&&a===b&&z===1))failures.push(row);}
    }
  return {schema:"p196-nine-even-third-new-scalar-diagnostic-v1",
    assignments,antecedents,failures,accepted,
    scope:"Only the new +4c third scalar; not the eleven reused accepted declarations.",
    native_proof:false,actual_orbit_occurrence:false,execution_count:1};
}
