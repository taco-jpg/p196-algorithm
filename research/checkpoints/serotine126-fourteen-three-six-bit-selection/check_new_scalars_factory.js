function checkNewFourteenSixCells(){
 const cell=(x,lo,hi,y,a,b)=>x<=18&&a<=1&&b<=1&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
 const result={schema:"p196-new-scalar-diagnostic-v1",claims:[],assignments:0,antecedents:0,failures:[],native_acceptance:false,accepted_scalar_reruns:0};
 for(const name of ["new_fourteen_third","new_seven_third"]){let count=0,antecedents=0;const solutions=[];
 for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let z=0;z<=1;z++)for(let t=0;t<=1;t++){count++;const yes=name==="new_fourteen_third"?cell(x,0,1-z,6+9*t,a,b):cell(x,1,1-z,3+10*(1-z)+4*t,a,b);if(yes){antecedents++;solutions.push({x,a,b,z,t});const ok=name==="new_fourteen_third"?(x===3+10*(1-z)+4*t&&a===1-z&&b===t):(x===1+15*(1-z)+2*t&&a===1-z&&b===0);if(!ok)result.failures.push({name,x,a,b,z,t});}}
 result.claims.push({name,assignments:count,antecedents,solutions});result.assignments+=count;result.antecedents+=antecedents;
 }return result;
}
