"use strict";
function cell(x,lo,hi,y,a,b){return x<=18&&a<=1&&b<=1&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;}
let profiles=[{source:[],low:[0],far:[0]}];const widths=[1];
for(const y of [5,9,10,15,9]){
 const next=[];for(const p of profiles)for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)if(cell(x,p.low.at(-1),p.far.at(-1),y,a,b))next.push({source:[...p.source,x],low:[...p.low,a],far:[...p.far,b]});profiles=next;widths.push(profiles.length);
}
const expected=[
{source:[2,9,15,7,4],low:[0,0,0,1,0,0],far:[0,1,1,0,0,1]},
{source:[2,14,14,17,4],low:[0,0,1,1,1,0],far:[0,1,1,1,0,0]},
{source:[2,14,14,17,9],low:[0,0,1,1,1,1],far:[0,1,1,1,0,0]}];
const key=p=>JSON.stringify(p),actual=profiles.map(key).sort(),want=expected.map(key).sort();
const checks=[
{id:"all-exact-linked-ng-cells",pass:JSON.stringify(actual)===JSON.stringify(want)},
{id:"neutral-nine-second-cell",pass:profiles.every(p=>p.source[1]===9+5*p.low[2]&&p.far[2]===1)},
{id:"neutral-nine-fifth-cell",pass:profiles.every(p=>p.source[4]===4+5*p.low[5]&&p.low[5]<=p.low[2]&&p.far[5]===1-p.low[2])},
{id:"a0-is-accepted-small-family-only",pass:profiles.filter(p=>p.low[2]===0).length===1&&profiles.find(p=>p.low[2]===0).source.join(",")==="2,9,15,7,4"},
{id:"a1-retains-both-fifth-bits",pass:profiles.filter(p=>p.low[2]===1).map(p=>p.low[5]).sort().join(",")==="0,1"}];
return{schema:"p196.ng5910159.new-linked-cell-review.v1",status:checks.every(c=>c.pass)?"PASS_LOCAL_ARITHMETIC":"FAIL",widths,profiles,checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,qualification:"New necessary local five-cell check only. No actual occurrence, common physical lift, accepted proof replay, old graph/table or native execution."};
