"use strict";
const cell=(x,lo,hi,y,a,b)=>x<=18&&a<2&&b<2&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
const rows=[];
for(let x=0;x<=18;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)if(a+b<=1)
 for(let v=0;v<=9;v++)for(let lo=0;lo<2;lo++)for(let hi=0;hi<2;hi++)
 if(cell(x,b,a,v,lo,hi)){
  if(!((a===0&&(x<=4||(b===1&&x===9)))||(a===1&&x>=9&&x<=14)))throw Error("sixth bound");
  rows.push({x,a,b,v,lo,hi});
 }
function carry(q){const c=[0];for(const x of q)c.push(Math.floor((x+c.at(-1))/10));return c;}
function ng(q){const c=carry(q),d=q.map((x,i)=>(x+c[i])%10);if(c.at(-1)!==0)throw Error("not NG");return d.map((x,i)=>x+d[d.length-1-i]);}
const witnesses=[
 [5,9,10,15,4,0,4,15,10,9,5],
 [5,9,10,15,9,0,9,15,10,9,5],
 [5,14,10,5,4,10,4,5,10,14,5]
].map(p=>{
 const q=ng(p),cp=carry(p),cq=carry(q);
 const symmetric=a=>a.every((x,i)=>x===a[a.length-1-i]);
 if(!symmetric(p)||p.some(x=>x>18)||p[5]%2!==0)throw Error("source not admissible");
 if(JSON.stringify(q.slice(0,5))!==JSON.stringify([11,9,1,11,9])||cq[4]!==1||cq[5]!==1||cq[7]!==0||cq[6]!==0)throw Error("ported witness");
 return {source:p,target:q,source_carry:cp,target_carry:cq};
});
return {status:"PASS_FRESH_SCALAR_AND_PHYSICAL_WORD_CHECK",sixth_profiles:rows,witnesses,
 qualification:"The three admissible folded words satisfy the exact local maps and requested ports at width11. None is asserted to occur in orbit196. No graph/orbit computation or Lean/native execution."};