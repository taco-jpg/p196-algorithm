function checkOnlyNewNineFourteenScalars() {
 const rows=[], failures=[]; let assignments=0, antecedents=0;
 const ng=(x,lo,hi,y,a,b)=>x<=18&&a<=1&&b<=1&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
 const add=(name,checked,hits,bad)=>{rows.push({name,assignments:checked,antecedents:hits,failures:bad.length});failures.push(...bad);assignments+=checked;antecedents+=hits;};
 let n=0,h=0,bad=[];
 for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++){n++;if(ng(x,1,0,18,a,b)){h++;if(!(x===8&&a===0&&b===1))bad.push({name:"ng_one_zero_eighteen",x,a,b});}}
 add("ng_one_zero_eighteen",n,h,bad);
 n=0;h=0;bad=[];
 for(let x=0;x<=18;x++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)for(let d=0;d<=1;d++){n++;if(c===Math.floor((x+d)/10)&&(x+b)%10+(5+9*b+c)%10===9){h++;if(!(x===4+9*c&&Math.floor((x+b)/10)===c))bad.push({name:"growing_nine_third",x,b,c,d});}}
 add("growing_nine_third",n,h,bad);
 n=0;h=0;bad=[];
 for(let x=0;x<=18;x++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){n++;if((x+b)%10+(5+9*b+c)%10===18){h++;bad.push({name:"growing_eighteen_third_impossible",x,b,c});}}
 add("growing_eighteen_third_impossible",n,h,bad);
 return {schema:"p196-new-only-scalar-diagnostic-v1",status:failures.length?"FAIL":"PASS",scope:"Only the three newly authored scalar statements; no donor, orbit or accepted proof enumeration.",assignments,antecedents,failures,checks:rows,old_scalar_or_proof_executions:0,native_execution:false,qualification:"The third statement is proved in source using the universal remainder bound; this diagnostic checks only the actual admissible x range and is not a Lean proof."};
}