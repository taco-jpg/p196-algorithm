"use strict";
function run() {
 const carry=(x,b)=>Math.floor((x+b)/10), digit=(x,b)=>(x+b)%10;
 function ng(out){let s=[{q:[],low:[0],far:[0]}];for(const y of out){const t=[];for(const a of s)for(let x=0;x<19;x++)for(let z=0;z<2;z++)if(carry(x,z)===a.far.at(-1)&&digit(x,a.low.at(-1))+digit(x,z)===y)t.push({q:[...a.q,x],low:[...a.low,carry(x,a.low.at(-1))],far:[...a.far,z]});s=t;}return s;}
 function growing(out){let s=[];for(let x=0;x<19;x++)for(let a=0;a<2;a++)if(1+digit(x,0)===out[0]&&carry(x,a)===1)s.push({q:[x],low:[0,carry(x,0)],far:[1,a]});for(let i=1;i<out.length;i++){const t=[];for(const a of s)for(let x=0;x<19;x++)for(let z=0;z<2;z++)if(carry(x,z)===a.far[i]&&digit(x,a.low[i])+digit(a.q[i-1],a.far[i])===out[i])t.push({q:[...a.q,x],low:[...a.low,carry(x,a.low[i])],far:[...a.far,z]});s=t;}return s;}
 const cases=[],checks=[];const test=(name,pass)=>checks.push({name,pass});
 for(let u=0;u<2;u++){
  const rows={u,first_ng:ng([13,5,9,15,5+9*u]),first_g:growing([13,5,9,15,5+9*u]),second_ng:ng([6,12,14,7,2+5*u]),second_g:growing([6,12,14,7,2+5*u]),third_ng:ng([3,6,7,3,11+2*u]),third_g:growing([3,6,7,3,11+2*u])};
  test("firstNG"+u,JSON.stringify(rows.first_ng)===JSON.stringify([{q:[6,12,14,7,2+5*u],low:[0,0,1,1,0,0],far:[0,1,1,0,0,1-u]}]));
  test("firstG"+u,rows.first_g.length===0);
  test("secondNG"+u,JSON.stringify(rows.second_ng)===JSON.stringify([{q:[3,6,7,3,11+2*u],low:[0,0,0,0,0,1],far:[0,0,0,0,1,u]}]));
  test("secondG"+u,rows.second_g.length===0);
  test("thirdNGhead"+u,rows.third_ng.every(r=>r.q.slice(0,3).join(",")==="1,13,3"));
  const expected=[];for(let a=0;a<2;a++)for(let f=0;f<2;f++)expected.push({q:[12,3+9*a,13,9,1+2*u],low:[0,1,a,1,1,0],far:[1,a,1,0,0,f]});
  test("thirdG"+u,JSON.stringify(rows.third_g)===JSON.stringify(expected));
  for(const [W,i,j]of[[5,0,4],[6,2,3],[7,2,4],[8,3,4]])test("width"+W+"_"+u,rows.third_g.every(r=>r.q[i]!==r.q[j]));
  test("width9_"+u,rows.third_g.every(r=>r.q[4]%2===1));
  cases.push(rows);
 }
 return {status:checks.every(c=>c.pass)?"PASS_LOCAL_EQUATIONS_ONLY":"FINDING",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,cases,checks,qualification:"Original bounded decimal cell equations only. No orbit occurrence, forward graph generation, accepted proof replay or Lean acceptance. The third NG alternative is removed only by the separately cited accepted actual_one_large theorem.",native_actions:0};
}
if(typeof module!=="undefined")module.exports=run;
if(typeof require!=="undefined"&&require.main===module)process.stdout.write(JSON.stringify(run(),null,2)+"\n");
