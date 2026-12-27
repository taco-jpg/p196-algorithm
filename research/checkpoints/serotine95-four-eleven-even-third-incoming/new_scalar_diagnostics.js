function runNewScalarDiagnostics() {
  const ng = { assignments: 0, satisfying_antecedents: 0, counterexamples: [], witnesses: [] };
  for (let b=0;b<=1;b++) for(let c=0;c<=1;c++) for(let a=0;a<=1;a++) for(let z=0;z<=1;z++) for(let x=0;x<=18;x++) {
    ng.assignments++;
    if(a!==Math.floor(x/10)||1!==Math.floor((x+z)/10)||5+5*b+2*c+10*(a+1)!==2*x+z) continue;
    ng.satisfying_antecedents++; const w={x,a,z,b,c};ng.witnesses.push(w);
    if(!(x===12+3*b+c&&a===1&&z===1-b))ng.counterexamples.push(w);
  }
  const growing={assignments:0,satisfying_antecedents:0,counterexamples:[],witnesses:[]};
  for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)for(let u=0;u<=1;u++)for(let v=0;v<=1;v++)for(let t=0;t<=1;t++)for(let l=0;l<=1;l++)for(let x=0;x<=18;x++){
    growing.assignments++;
    if(b>u||l!==Math.floor((x+u)/10)||v!==Math.floor((x+t)/10)||5+5*b+2*c!==(x+u)%10+(7+2*b+9*u+v)%10)continue;
    growing.satisfying_antecedents++;const w={x,l,u,v,t,b,c};growing.witnesses.push(w);
    const z0=b===0&&c===1&&((u===0&&v===0&&x===0&&l===0)||(u===1&&v===0&&x===0&&l===0)||(u===1&&v===1&&x===9&&l===1&&t===1));
    const z1=b===1&&u===1&&x===1+2*c+9*v&&l===v;
    if(!(z0||z1))growing.counterexamples.push(w);
  }
  return {schema:"root95-new-four-eleven-even-third-scalars-v1",status:ng.counterexamples.length||growing.counterexamples.length?"FAIL":"PASS",ng,growing,classification:"COMPUTATIONAL_EVIDENCE_ONLY_NOT_LEAN_VERIFICATION",new_native_executions:0,accepted_scalar_retests:0};
}
