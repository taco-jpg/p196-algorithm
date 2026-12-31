"use strict";
function cell(x,lo,hi,y,a,b){return x<=18&&a<=1&&b<=1&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;}
const specs=[{id:"fifth_79016",xmax:13,lo:0,hi:1,max:9},{id:"fifth_1418113",xmax:9,lo:1,hi:1,max:0},{id:"sixth_790169",xmax:16,lo:0,hi:1,max:13},{id:"sixth_14181130",xmax:13,lo:1,hi:1,max:8}];
const cases=specs.map(s=>{const rows=[];for(let x=0;x<=s.xmax;x++)for(let y=0;y<=18;y++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)if(cell(x,s.lo,s.hi,y,a,b))rows.push({x,y,a,b});return{...s,rows,pass:rows.length>0&&rows.every(r=>r.y<=s.max),observed_max:Math.max(...rows.map(r=>r.y))};});
const impossible=[];for(let x=0;x<=18;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)if(cell(x,1,0,0,a,b))impossible.push({x,a,b});
const checks=cases.map(c=>({id:c.id,pass:c.pass}));checks.push({id:"low1_far0_output0_impossible",pass:impossible.length===0});
return{schema:"p196.1418113.new-local-upper-cells.v1",cases,impossible,checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,scope:"New single-cell consequences only; no inverse graph, orbit computation, accepted proof replay or native execution."};
