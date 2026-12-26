function checkCorrectedGrowingFourZeroThird(){
 const matches=[],failures=[];let tested=0;
 for(let x=0;x<=18;x++)for(let z=0;z<=1;z++)for(let f=0;f<=1;f++)for(let g=0;g<=1;g++)for(let c=0;c<=1;c++){
  tested++;
  if(f!==Math.floor((x+g)/10)||(x+z)%10+(7+9*z+f)%10!==5+3*c)continue;
  const a=[x,z,f,g,c];matches.push(a);
  if(!(c===1&&x===1+9*f&&Math.floor((x+z)/10)===f))failures.push(a);
 }
 return {schema:"p196-corrected-growing-four-zero-third-check-v1",status:failures.length?"COUNTEREXAMPLE":"ALL_BOUNDED_IMPLICATIONS_HOLD",bounds:[18,1,1,1,1],tested,matches,failures,removed_false_conjunct:"f <= z",prior_two_counterexamples_retained:true,native_acceptance:false,scope:"Only corrected third-column scalar implication; the seven previously passing scalar predicates are not reexecuted."};
}
