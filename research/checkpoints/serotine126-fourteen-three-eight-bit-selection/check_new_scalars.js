return function checkNewG14SelectorScalars() {
 const rows=[],failures=[];let assignments=0,antecedents=0;
 const ng=(x,lo,hi,y,a,b)=>a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
 function check(name,args,premise,claim){assignments++; if(premise){antecedents++;rows.push({name,args});if(!claim)failures.push({name,args});}}
 for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let z=0;z<=1;z++){
  check("ng_r_second",{x,a,b,z},ng(x,0,1,1+5*z,a,b),x===10+3*z&&a===1&&b===1-z);
  check("ng_s_second",{x,a,b,z},ng(x,0,1,10+3*z,a,b),x===15+z&&a===1&&b===z);
  for(let t=0;t<=1;t++)check("ng_r_third",{x,a,b,z,t},ng(x,1,1-z,4+10*(1-z)+4*t,a,b),x===1+15*(1-z)+2*t&&a===1-z&&b===1);
  for(let c=0;c<=1;c++){
   const common=a===Math.floor((x+1)/10)&&b===Math.floor((x+c)/10);
   check("growing_r_second",{x,a,b,c,z},common&&(x+1)%10+(16+b)%10===1+5*z,z===1&&b===0&&x===9&&a===1&&c===0);
   check("growing_s_second",{x,a,b,c,z},common&&(x+1)%10+(12+b)%10===10+3*z,z===0&&x===7+9*b&&a===b);
  }
 }
 for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)for(let h=0;h<=1;h++)for(let t=0;t<=1;t++){
  const premise=a===Math.floor((x+b)/10)&&c===Math.floor((x+h)/10)&&(x+b)%10+(7+9*b+c)%10===16+2*t;
  check("growing_s_third",{x,a,b,c,h,t},premise,t===0&&x===9+9*c&&a===c&&b<=c&&h<=c);
 }
 for(let r=0;r<10;r++)for(let t=0;t<=1;t++)
  check("growing_r_third_impossible_residue",{r,t},r+9===4+4*t,false);
 return {schema:"p196-g14-selector-new-scalar-diagnostic-v1",assignments,antecedents,failures,rows,exhaustive_scope:"Only the listed new scalar bounded domains; the final impossibility check enumerates the complete mod10 residue range.",native_acceptance:false,prior_census_rerun:false};
}