function oneFourSevenScalarDiagnostic() {
  const cells = [
    {name:"one_four_second_scalar", domain:{x:[0,18],b:[0,1],c:[0,1]}, evaluated:0, antecedents:[], failures:[]},
    {name:"one_four_seven_third_scalar", domain:{x:[0,18],b:[0,1],c:[0,1],h:[0,1]}, evaluated:0, antecedents:[], failures:[]}
  ];
  for(let x=0;x<=18;x++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){
    cells[0].evaluated++;
    if(b===Math.floor((x+c)/10) && (x+1)%10+(10+b)%10===4){
      const row={x,b,c};cells[0].antecedents.push(row);
      if(x!==3+9*b)cells[0].failures.push(row);
    }
    for(let h=0;h<=1;h++){
      cells[1].evaluated++;
      if(c===Math.floor((x+h)/10) && (x+b)%10+(3+9*b+c)%10===7){
        const row={x,b,c,h};cells[1].antecedents.push(row);
        if(x!==4+9*c)cells[1].failures.push(row);
      }
    }
  }
  return {schema:"p196-new-scalar-diagnostic/v1",status:"COMPUTATIONAL_DIAGNOSTIC_ONLY",lean_established:false,run_count:1,cells,assignments:cells.reduce((n,c)=>n+c.evaluated,0),antecedents:cells.reduce((n,c)=>n+c.antecedents.length,0),failures:cells.reduce((n,c)=>n+c.failures.length,0),old_proofs_reexecuted:0};
}
