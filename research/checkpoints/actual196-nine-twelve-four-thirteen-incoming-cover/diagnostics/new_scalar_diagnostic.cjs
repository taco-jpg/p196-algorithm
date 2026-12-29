"use strict";
module.exports=function newScalarDiagnostic(){
 const groups=[],failures=[];
 function group(name,enumerate){const g={name,assignments:0,eligible:[]};enumerate((input,premise,claim)=>{g.assignments++;if(premise){g.eligible.push(input);if(!claim)failures.push({name,input});}});groups.push(g);}
 const bit=[0,1],div=x=>Math.floor(x/10),ng=(x,lo,hi,y,l,h)=>l===div(x+lo)&&hi===div(x+h)&&y+10*(l+hi)===2*x+lo+h;
 group("ng_zero_one_twelve",add=>{for(let x=0;x<=18;x++)for(const l of bit)for(const h of bit)add({x,l,h},ng(x,0,1,12,l,h),x===16&&l===1&&h===0);});
 group("ng_one_zero_four_thirteen",add=>{for(let x=0;x<=18;x++)for(const u of bit)for(const l of bit)for(const h of bit)add({x,u,l,h},ng(x,1,0,4+9*u,l,h),x===1+5*u&&l===0&&h===1-u);});
 group("ng_zero_one_fourth_le_seventeen",add=>{for(let x=0;x<=18;x++)for(const l of bit)for(const h of bit){const y=2*x+h-10*(l+1);add({x,y,l,h},y>=0&&ng(x,0,1,y,l,h),y<=17);}});
 group("growing_nine_twelve_second",add=>{for(let x=0;x<=18;x++)for(const a of bit)for(const b of bit)add({x,a,b},a===div(x+b)&&12===(x+1)%10+(18+a)%10,x===3+9*a&&div(x+1)===a);});
 group("growing_third_both_input_bits",add=>{for(let x=0;x<=18;x++)for(const u of bit)for(const a of bit)for(const b of bit)for(const c of bit)add({x,u,a,b,c},b===div(x+c)&&4+9*u===(x+a)%10+(3+9*a+b)%10,u===0?(x===1+9*b&&div(x+a)===b):(a===0&&b===1&&c===1&&x===9&&div(x+a)===0));});
 group("growing_low_fourth_bounds",add=>{for(let x=0;x<=18;x++)for(const b of bit)for(const c of bit){const y=(x+b)%10+(1+9*b+c)%10;add({x,b,c,y},true,1-b<=y&&y<=11-b);}});
 return {schema:"p196-new-scalar-diagnostic-v1",task:"M190",assignments:groups.reduce((n,g)=>n+g.assignments,0),eligible:groups.reduce((n,g)=>n+g.eligible.length,0),failures,groups,executions:1,qualification:"One new bounded scalar diagnostic only. No orbit search, old suite, generic-width census, Lean proof, or actual196 occurrence is credited. Scalar proofs remain explicit Lean bit splits."};
};