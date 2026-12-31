function exactEighteenCell() {
  const rows=[];
  for(let b=0;b<2;b++)for(let f=0;f<2;f++)for(let r=0;r<2;r++)for(let x=0;x<=18;x++) {
    if(b!==Math.floor((8+9*b+f)/10)||f!==Math.floor((x+r)/10))continue;
    const output=(x+b)%10+(8+9*b+f)%10;
    if(output===18)rows.push({x,b,f,r,output});
  }
  return {schema:"p196-new-eight-eighteen-cell-diagnostic-v2",scope:"Only the exact third growing cell after existing balances5/7 and7/8. Both the previous-column reflected recurrence and the terminal next-column recurrence are retained. No orbit or old inverse graph.",rows,count:rows.length,status:"LOCAL_COEFFICIENT_EVIDENCE_NOT_LEAN"};
}