"use strict";
const target=[11,9,1,11,9];
function cell(x,lo,hi,y,a,b) {
 return x<=18 && a<=1 && b<=1 &&
  a===Math.floor((x+lo)/10) && hi===Math.floor((x+b)/10) &&
  y+10*(a+hi)===2*x+lo+b;
}
let rows=[{p:[],low:[0],far:[0]}], visits=0;
for(const y of target){
 const next=[];
 for(const row of rows) for(let x=0;x<=18;x++)
  for(let a=0;a<2;a++)for(let b=0;b<2;b++){
   visits++;
   if(cell(x,row.low.at(-1),row.far.at(-1),y,a,b))
    next.push({p:[...row.p,x],low:[...row.low,a],far:[...row.far,b]});
  }
 rows=next;
}
const expected=[
 {p:[5,9,10,15,4],low:[0,0,0,1,1,0],far:[0,1,1,1,0,0]},
 {p:[5,9,10,15,9],low:[0,0,0,1,1,1],far:[0,1,1,1,0,0]},
 {p:[5,14,10,5,4],low:[0,0,1,1,0,0],far:[0,1,1,0,0,1]}
];
if(JSON.stringify(rows)!==JSON.stringify(expected))throw Error("exact profile mismatch");
return {status:"PASS_FINITE_LOCAL_EQUATIONS_ONLY",visits,profiles:rows,
 assertions:2,failed:0,
 qualification:"Exact NgCell necessary conditions only; no actual occurrence, Lean verification, global inverse layers, or native execution."};
