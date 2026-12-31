"use strict";
function rows(lo,hi,xMax){
 const out=[];
 for(let x=0;x<=xMax;x++)for(let b=0;b<=1;b++){
  const a=Math.floor((x+lo)/10),y=2*x+lo+b-10*(a+hi);
  if(a<=1&&Math.floor((x+b)/10)===hi&&y>=0)out.push({x,y,a,b});
 }
 return out;
}
const specs=[
 {id:"new_79016_fifth",lo:0,hi:1,xMax:13,yMax:9},
 {id:"new_1418113_fifth",lo:1,hi:1,xMax:9,yMax:0},
 {id:"new_790169_sixth",lo:0,hi:1,xMax:16,yMax:13},
 {id:"new_14181130_sixth",lo:1,hi:1,xMax:13,yMax:8}
];
const cases=specs.map(s=>({...s,rows:rows(s.lo,s.hi,s.xMax)}));
const checks=cases.map(c=>({id:c.id,pass:c.rows.length>0&&c.rows.every(r=>r.y<=c.yMax)&&Math.max(...c.rows.map(r=>r.y))===c.yMax}));
const neutralAfterBound=rows(0,1,13).filter(r=>r.y===9);
checks.push({id:"new bounded neutral-nine singleton",pass:JSON.stringify(neutralAfterBound)===JSON.stringify([{x:9,y:9,a:0,b:1}])});
const impossible=rows(1,0,18).filter(r=>r.y===0);
checks.push({id:"new zero-fifth low1 high0 contradiction",pass:impossible.length===0});
const nineLeaf=rows(1,1,18).filter(r=>r.y===9);
checks.push({id:"new ninth-output leaf x14",pass:JSON.stringify(nineLeaf)===JSON.stringify([{x:14,y:9,a:1,b:0}])});
return{schema:"p196.14181-new-cell-independent-review.v1",status:"LOCAL_EQUATION_CHECK_ONLY",cases,neutralAfterBound,impossible,nineLeaf,checks,passed:checks.filter(r=>r.pass).length,failed:checks.filter(r=>!r.pass).length,qualification:"Only new single-cell consequences of the original carry equations. No accepted theorem/certificate execution, graph recomputation, orbit or common-lift claim.",native_actions:0};

