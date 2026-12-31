function exactEighteenCell() {
  const rows=[];
  for(let b=0;b<2;b++)for(let f=0;f<2;f++)for(let x=0;x<=18;x++) {
    if(b!==Math.floor((x+f)/10))continue;
    const output=(x+b)%10+(8+9*b+f)%10;
    rows.push({x,b,f,output});
  }
  return {schema:"p196-new-eight-eighteen-cell-diagnostic-v1",scope:"Only the exact third growing cell after existing balances 5/7 and7/8. No orbit or old inverse graph.",rows,count:rows.length,max_output:Math.max(...rows.map(x=>x.output)),eighteen:rows.filter(x=>x.output===18),status:"LOCAL_COEFFICIENT_EVIDENCE_NOT_LEAN"};
}