function diagnoseNewOneFiveSixScalars(){
 const second={assignments:0,antecedents:0,failures:[]},third={assignments:0,antecedents:0,failures:[]},center={assignments:0,antecedents:0,failures:[]};
 for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let h=0;h<=1;h++){
  second.assignments++;
  if(b!==Math.floor((x+h)/10)||(x+1)%10+(10+b)%10!==5+a)continue;
  second.antecedents++;if(x!==4+a+9*b)second.failures.push({x,a,b,h});
 }
 for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let c=0;c<=1;c++)for(let b=0;b<=1;b++)for(let h=0;h<=1;h++)for(let t=0;t<=1;t++){
  third.assignments++;
  if(h!==Math.floor((x+t)/10)||(x+b)%10+(4+a+9*b+h)%10!==10+Math.floor((5*a+3*c)/2))continue;
  third.antecedents++;
  const q=6-a+Math.floor((5*a+3*c)/2);
  if(x!==q+9*h||Math.floor((x+b)/10)!==h||(a===1&&c===1&&!(b<=h&&t<=h)))third.failures.push({x,a,c,b,h,t});
 }
 for(let a=0;a<=1;a++)for(let c=0;c<=1;c++)for(let h=0;h<=1;h++)for(let n=0;n<=9;n++){
  center.assignments++;
  if(6-a+Math.floor((5*a+3*c)/2)+9*h!==2*n)continue;
  center.antecedents++;if(h!==Math.max(a,c))center.failures.push({a,c,h,n});
 }
 return {schema:"p196-new-cell-diagnostic-v1",second,third,center,total_assignments:second.assignments+third.assignments+center.assignments,total_antecedents:second.antecedents+third.antecedents+center.antecedents,total_failures:second.failures.length+third.failures.length+center.failures.length,scope:"Only the two genuinely new growing cells and their new width-five parity consequence. Accepted helpers are neither executed nor enumerated. This is bounded arithmetic evidence, not Lean or actual-orbit acceptance.",executions:1};
}
console.log(JSON.stringify(diagnoseNewOneFiveSixScalars(),null,2));
