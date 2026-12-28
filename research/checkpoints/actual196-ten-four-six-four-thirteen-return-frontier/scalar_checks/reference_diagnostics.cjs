"use strict";
// Reproduction source for the two already captured fresh diagnostic cases.
// This file was saved after capture and was not invoked during admission.
function referenceDiagnostics(){
 const results=[];let n=0,matched=0,bad=[];
 for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let v=0;v<=1;v++)for(let t=0;t<=1;t++)for(let c=0;c<=1;c++){
  n++;if(v===Math.floor((x+t)/10)&&4+9*c===(x+a)%10+(1+9*a+v)%10){matched++;if(!(c===0&&x===3+9*v))bad.push({x,a,v,t,c});}
 }
 results.push({name:"growing_ten_four_six_four_thirteen_fourth_scalar",states:n,satisfying:matched,counterexamples:bad});
 n=0;matched=0;bad=[];
 for(let x=0;x<=18;x++)for(let l=0;l<=1;l++)for(let h=0;h<=1;h++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){
  n++;if(l===Math.floor(x/10)&&b===Math.floor((x+h)/10)&&4+9*c+10*(l+b)===2*x+h){matched++;if(!(x===2+10*b+4*c&&l===b&&h===c))bad.push({x,l,h,b,c});}
 }
 results.push({name:"ng_zero_bit_four_thirteen",states:n,satisfying:matched,counterexamples:bad});return results;
}
module.exports={referenceDiagnostics};
