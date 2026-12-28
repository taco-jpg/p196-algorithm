
function arithmeticChecks(){
 const checks=[],rows=[];
 const add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail?{detail}:{})});
 const matches=[];
 for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){
  if(b===Math.floor((x+c)/10)&&11===(x+a)%10+(4+9*a+b)%10)matches.push({x,a,b,c,conclusion:x===7+9*b});
 }
 add("new.third.scalar.full.bounded.domain",matches.length===8&&matches.every(x=>x.conclusion),{total_assignments:152,satisfying_assignments:matches.length,rows:matches});
 const ng=(x,lo,hi,y,a,b)=>a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
 const cells=[
  {lo:0,hi:1,y:10,expected:[15,1,0]},
  {lo:0,hi:1,y:2,expected:[11,1,0]},
  {lo:1,hi:0,y:8,expected:[3,0,1]},
  {lo:0,hi:1,y:15,expected:[17,1,1]},
  {lo:0,hi:1,y:3,expected:[11,1,1]},
  {lo:1,hi:1,y:17,expected:[18,1,0]}
 ];
 for(const cell of cells){
  const selected=[];
  for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)if(ng(x,cell.lo,cell.hi,cell.y,a,b))selected.push([x,a,b]);
  rows.push({...cell,selected});
  add("new.ng.cell."+cell.lo+"."+cell.hi+"."+cell.y,JSON.stringify(selected)===JSON.stringify([cell.expected]));
 }
 const fourth=[];
 for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)fourth.push({b,c,value:(7+9*b+c)%10});
 add("new.fourth.summand.bound",fourth.every(x=>x.value<=8),{rows:fourth});
 const tenFour=[];
 for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)tenFour.push((x+1)%10+(14+a)%10);
 add("new.ten.four.growing.third.bound",Math.max(...tenFour)===14&&tenFour.every(x=>x<17),{assignments:38,maximum:Math.max(...tenFour)});
 return {schema:"p196-new-scalar-arithmetic-evidence-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,new_ng_cells:rows,execution_count:1,qualification:"Bounded arithmetic evidence for the new scalar steps only. This is not Lean compilation, an orbit search, a graph census, or a P196 proof.",native_acceptance:false};
}
