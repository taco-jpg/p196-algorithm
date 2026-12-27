function diagnoseNewCells() {
  const rows=[];
  function add(name,assignments,witnesses,failures) { rows.push({name,assignments,antecedents:witnesses.length,witnesses,failures}); }
  {
    let n=0; const witnesses=[],failures=[];
    for(let x=0;x<=18;x++) for(let a=0;a<=1;a++) for(let z=0;z<=1;z++) {
      n++;
      if(a===Math.floor(x/10) && 1===Math.floor((x+z)/10) &&
          12+10*(a+1)===2*x+z) {
        const w={x,a,z}; witnesses.push(w);
        if(!(x===16 && a===1 && z===0)) failures.push(w);
      }
    }
    add("new_ng_zero_one_twelve",n,witnesses,failures);
  }
  {
    let n=0; const witnesses=[],failures=[];
    for(let x=0;x<=18;x++) for(let u=0;u<=1;u++) for(let v=0;v<=1;v++) {
      n++;
      if(u===Math.floor((x+v)/10) && (x+1)%10+(11+u)%10===5) {
        const w={x,u,v}; witnesses.push(w);
        if(x!==3+9*u) failures.push(w);
      }
    }
    add("new_growing_head_eleven_second_five",n,witnesses,failures);
  }
  {
    let n=0; const witnesses=[],failures=[];
    for(let x=0;x<=18;x++) for(let l=0;l<=1;l++) for(let u=0;u<=1;u++)
    for(let v=0;v<=1;v++) for(let t=0;t<=1;t++) for(let b=0;b<=1;b++)
    for(let c=0;c<=1;c++) {
      n++;
      if(l===Math.floor((x+u)/10) && v===Math.floor((x+t)/10) &&
          (x+u)%10+(3+b+9*u+v)%10===12+3*b+c) {
        const w={x,l,u,v,t,b,c}; witnesses.push(w);
        const allowed=b===0 && (
          (c===0 && (
            (u===0 && v===0 && x===9 && l===0 && t===0) ||
            (u===0 && v===1 && x===18 && l===1) ||
            (u===1 && v===1 && x===18 && l===1))) ||
          (c===1 && u===0 && v===1 && x===9 && l===0 && t===1));
        if(!allowed) failures.push(w);
      }
    }
    add("new_growing_two_five_upper_third",n,witnesses,failures);
  }
  return {schema:"p196-new-only-scalar-diagnostic-v1",scope:"Three uncovered scalar cells only; no accepted scalar replay, no Lean execution.",
    rows,assignments:rows.reduce((n,r)=>n+r.assignments,0),
    antecedents:rows.reduce((n,r)=>n+r.antecedents,0),
    failure_count:rows.reduce((n,r)=>n+r.failures.length,0)};
}
