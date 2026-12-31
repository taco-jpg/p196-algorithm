"use strict";
const profiles=[];
for(let x=0;x<=18;x++)for(let b=0;b<2;b++)for(let z=0;z<2;z++)for(let r=0;r<2;r++){
  if(b>z||z!==Math.floor((x+r)/10))continue;
  const v=(x+b)%10+(9*b+z)%10;
  if(v<9||v>10)continue;
  profiles.push({x,b,z,r,v});
}
const expected=[
{x:9,b:0,z:0,r:0,v:9},
{x:9,b:0,z:1,r:1,v:10},
{x:18,b:0,z:1,r:0,v:9},
{x:18,b:0,z:1,r:1,v:9},
{x:18,b:1,z:1,r:0,v:9},
{x:18,b:1,z:1,r:1,v:9}
];
const checks=[
{id:"complete-exact-six-profiles",pass:JSON.stringify(profiles)===JSON.stringify(expected)},
{id:"scalar-conclusion",pass:profiles.every(p=>[0,1].some(c=>p.x===9+9*c&&p.b<=c&&c<=p.z&&Math.floor((p.x+p.b)/10)===c&&p.v===9+(1-c)*p.z&&(c!==0||p.r===p.z)))},
{id:"both-source-sixth-values-retained",pass:JSON.stringify([...new Set(profiles.map(p=>p.x))])==="[9,18]"},
{id:"both-current-sixth-values-retained",pass:JSON.stringify([...new Set(profiles.map(p=>p.v))].sort())==="[10,9]"}
];
return {schema:"p196.b514-high-sixth.local-cell-check.v1",scope:"Only the private high_sixth_cell hypotheses over their full finite domain. No orbit, inverse graph, old finite table, or occurrence calculation.",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,profiles,native:0};
