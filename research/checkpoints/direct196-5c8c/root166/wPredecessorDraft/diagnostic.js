"use strict";
const div=x=>Math.floor(x/10),mod=x=>x%10;
function invNG(target){
 let states=[{q:[],low:[0],far:[0]}];
 for(const value of target){
  const out=[];
  for(const s of states)for(let x=0;x<19;x++)for(let f=0;f<2;f++){
   const i=s.q.length,l=s.low[i],b=s.far[i];
   if(div(x+f)!==b||mod(x+l)+mod(x+f)!==value)continue;
   out.push({q:s.q.concat(x),low:s.low.concat(div(x+l)),far:s.far.concat(f)});
  }
  states=out;
 }
 return states;
}
function invG(target){
 let states=[];
 for(let x=1;x<19;x++)for(let f=0;f<2;f++){
  if(div(x+f)===1&&1+mod(x)===target[0])
   states.push({q:[x],low:[0,div(x)],far:[1,f]});
 }
 for(let i=1;i<target.length;i++){
  const out=[];
  for(const s of states)for(let x=0;x<19;x++)for(let f=0;f<2;f++){
   const l=s.low[i],b=s.far[i],prev=s.q[i-1];
   if(div(x+f)!==b||mod(x+l)+mod(prev+b)!==target[i])continue;
   out.push({q:s.q.concat(x),low:s.low.concat(div(x+l)),far:s.far.concat(f)});
  }
  states=out;
 }
 return states;
}
const records=[];
for(let a=0;a<2;a++)for(let u=0;u<2;u++){
 const W=[12,3+9*a,13,9,1+2*u];
 const Qng=invNG(W),Qg=invG(W);
 const second=Qng.map(q=>({Q:q,NG:invNG(q.q),G:invG(q.q)}));
 records.push({a,u,W,first:{NG:Qng,G:Qg},second});
}
return {schema:"p196-two-before-W-original-equations-local-diagnostic-v1",qualification:"New bounded five-cell arithmetic only. No graph generation, actual-occurrence claim or Lean acceptance.",records};