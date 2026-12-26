function checkNewScalar(){
 const assignments=[],solutions=[],failures=[];
 for(let x=0;x<=18;x++)for(let l=0;l<=1;l++)for(let h=0;h<=1;h++){
  const antecedent=l===Math.floor(x/10)&&1===Math.floor((x+h)/10)&&9+10*(l+1)===2*x+h;
  const conclusion=x===9+5*l&&h===1;
  const r={x,l,h,antecedent,conclusion};
  assignments.push(r);if(antecedent)solutions.push(r);if(antecedent&&!conclusion)failures.push(r);
 }
 return {schema:"p196-fourteen-thirteen-new-scalar-diagnostic-v1",scope:"Only the new NgCell x 0 1 9 l h implication; no accepted donor predicate or full proof enumeration.",assignments:assignments.length,antecedents:solutions.length,failures:failures.length,solutions,counterexamples:failures,rows:assignments};
}
