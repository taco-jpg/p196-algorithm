"use strict";
function diagnostic(){
 const rows=[],ng=(x,lo,hi,y,l,h)=>l===Math.floor((x+lo)/10)&&hi===Math.floor((x+h)/10)&&y+10*(l+hi)===2*x+lo+h;
 let assignments=0;const add=(name,v,premise,conclusion)=>{assignments++;if(premise)rows.push({name,values:v,passed:conclusion});};
 for(let x=0;x<=18;x++)for(let u=0;u<=1;u++)for(let l=0;l<=1;l++)for(let h=0;h<=1;h++){
  add("ng-second",{x,u,l,h},ng(x,0,1,7+9*u,l,h),x===13+5*u&&l===1&&h===1-u);
  add("ng-third",{x,u,l,h},ng(x,1,1-u,5,l,h),x===12-10*u&&l===1-u&&h===0);
  add("ng-fourth",{x,u,l,h},ng(x,1-u,0,9,l,h),x===4+5*l&&u+l<=1&&h===u);
 }
 for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)add("g-head",{x,a,b},13+10*a===x+1&&1===Math.floor((x+b)/10),x===12&&a===0);
 for(let x=0;x<=18;x++)for(let u=0;u<=1;u++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)add("g-second",{x,u,a,b},a===Math.floor((x+b)/10)&&7+9*u===x%10+(12+a)%10,u===0&&x===5+9*a&&Math.floor(x/10)===a);
 for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)add("g-third",{x,a,b,c},b===Math.floor((x+c)/10)&&5===(x+a)%10+(5+9*a+b)%10,x===9*b&&b<=a&&b<=c&&Math.floor((x+a)/10)===b);
 for(let x=0;x<=18;x++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)for(let t=0;t<=1;t++)add("g-fourth",{x,b,c,t},b<=c&&c===Math.floor((x+t)/10)&&9===(x+b)%10+(9*b+c)%10,x===9+9*c&&t<=c&&Math.floor((x+b)/10)===c);
 return{assignments,eligible:rows.length,counts:Object.fromEntries([...new Set(rows.map(x=>x.name))].map(n=>[n,rows.filter(x=>x.name===n).length])),rows,counterexamples:rows.filter(x=>!x.passed)};
}
module.exports={diagnostic};
