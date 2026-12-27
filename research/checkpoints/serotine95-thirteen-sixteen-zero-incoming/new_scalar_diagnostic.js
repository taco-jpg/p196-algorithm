function diagnoseThirteenSixteenZeroNewCells() {
 const rows=[];
 for(const target of [{name:"NgCell_0_1_16",lo:0,hi:1,y:16},{name:"NgCell_1_0_0",lo:1,hi:0,y:0}]){
  let assignments=0,antecedents=0;const witnesses=[],failures=[];
  for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++){
   assignments++;
   const h=a===Math.floor((x+target.lo)/10)&&target.hi===Math.floor((x+b)/10)&&target.y+10*(a+target.hi)===2*x+target.lo+b;
   if(!h)continue;antecedents++;const w={x,a,b};witnesses.push(w);
   const valid=target.name==="NgCell_0_1_16"&&x===18&&a===1&&b===0;
   if(!valid)failures.push(w);
  }
  rows.push({name:target.name,assignments,antecedents,witnesses,failures});
 }
 return {schema:"p196-root95-new-two-cell-diagnostic-v1",scope:"Only the two new target16 and target0 cells; no accepted scalar or proof replay.",rows,assignments:rows.reduce((n,x)=>n+x.assignments,0),antecedents:rows.reduce((n,x)=>n+x.antecedents,0),failure_count:rows.reduce((n,x)=>n+x.failures.length,0),native_acceptance:false};
}