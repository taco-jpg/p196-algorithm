"use strict";
const G=JSON.parse(input.graph);
const core=9,clock=[1,0,0,0,1,0,0,0,0];
const initial=new Map();for(const id of G.seeds){const a=G.states[id].slice(0,3*core);initial.set(a.join(","),a);}
function next(v,keepNine=true){
 let p=[];
 for(let q=0;q<=18;q++)for(let b=0;b<=1;b++)if(Math.floor((q+b)/10)===v[2])p.push([{q,l:v[1],b:v[2],u:Math.floor((q+v[1])/10),v:b}]);
 for(let r=0;r<core-1;r++){const out=[];for(const a of p){const z=a[r],n=clock[r]?((z.q+z.l)%10+(v[3*r]+z.b)%10):((z.q+z.l)%10+(z.q+z.v)%10);
  if(n>18)continue;for(let b=0;b<=1;b++)if(Math.floor((n+b)/10)===v[3*(r+1)+2])out.push([...a,{q:n,l:v[3*(r+1)+1],b:v[3*(r+1)+2],u:Math.floor((n+v[3*(r+1)+1])/10),v:b}]);
 }p=out;}return keepNine?p.filter(a=>a[8].q===9):p;
}
const sets=[initial],traces=[];
for(let t=0;t<3;t++){const out=new Map();let edges=0;for(const a of sets[t].values())for(const b of next(a,t<2)){edges++;const v=b.flatMap(z=>[z.q,z.u,z.v]);out.set(v.join(","),v);}sets.push(out);traces.push({step:t+1,edges,unique:out.size,values:[...new Set([...out.values()].map(z=>Array.from({length:9},(_,i)=>z[3*i]).join(",")))]});}
return JSON.stringify({schema:"independent_unrestricted_third_column_validation_v1",qualification:"Necessary local carry equations only; no global orbit realization or Lean execution.",initial:initial.size,traces},null,2)+"\n";