"use strict";
function run(baseCode) {
  const original = new Function(baseCode+";return run;")()();
  const carry=(x,b)=>Math.floor((x+b)/10), digit=(x,b)=>(x+b)%10;
  const rows=[];
  for(let u=0;u<2;u++) for(let k=0;k<2;k++) for(let j=0;j<2;j++)
  for(let ell=0;ell<2;ell++) for(let m=0;m<2;m++) for(let w5=0;w5<19;w5++) {
    if(carry(w5,j)!==k)continue;
    const z5=digit(w5,0)+digit(1+2*u,k);
    if(z5>18||carry(z5,ell)!==u)continue;
    const y5=digit(z5,1)+digit(z5,ell);
    if(y5>18||carry(y5,m)!==1-u)continue;
    const d5=digit(y5,0)+digit(y5,m);
    if(d5>18)continue;
    rows.push({u,k,j,ell,m,w5,z5,y5,d5});
  }
  const ten=rows.filter(x=>x.k===0&&x.w5===1+2*x.u&&x.j===1&&x.ell===1&&x.m===0);
  const eleven=rows.filter(x=>x.w5%2===0&&x.j===0&&
    carry(x.w5,0)===x.k&&carry(x.z5,1)===x.ell&&carry(x.y5,0)===x.m);
  function forward(q){
    const c=[0],d=[];
    for(let i=0;i<q.length;i++){d.push(digit(q[i],c[i]));c.push(carry(q[i],c[i]));}
    if(c.at(-1))d.push(c.at(-1));
    return {carry:c,output:d,q:d.map((x,i)=>x+d[d.length-1-i])};
  }
  function admissible(q){return q.length>0&&q[0]>0&&q.every((x,i)=>x>=0&&x<=18&&x===q[q.length-1-i]&&(i!==q.length-1-i||x%2===0));}
  const models=[];
  for(const row of eleven)for(let a=0;a<2;a++){
    const start=[12,3+9*a,13,9,1+2*row.u,row.w5,1+2*row.u,9,13,3+9*a,12];
    const g=forward(start),ng2=forward(g.q),ng1=forward(ng2.q);
    models.push({a,...row,w:start,z:g.q,y:ng2.q,current:ng1.q,carryW:g.carry,carryZ:ng2.carry,carryY:ng1.carry,
      all_admissible:[start,g.q,ng2.q,ng1.q].every(admissible)});
  }
  const tests=[
    ["initial22",original.passed===22&&original.failed===0],
    ["sixth136",rows.length===136],
    ["u0_80",rows.filter(x=>x.u===0).length===80],
    ["u1_56",rows.filter(x=>x.u===1).length===56],
    ["width10_empty",ten.length===0],
    ["width11_8necessary",eleven.length===8],
    ["width11_16admissible_models",models.length===16&&models.every(x=>x.all_admissible)],
    ["all_a_u_k_retained",new Set(models.map(x=>[x.a,x.u,x.k].join(","))).size===8],
    ["same_five_heads",models.every(x=>JSON.stringify(x.z.slice(0,5))===JSON.stringify([3,6,7,3,11+2*x.u])&&
      JSON.stringify(x.y.slice(0,5))===JSON.stringify([6,12,14,7,2+5*x.u])&&
      JSON.stringify(x.current.slice(0,5))===JSON.stringify([13,5,9,15,5+9*x.u]))],
    ["actual_sixth_values",models.every(x=>x.z[5]===x.z5&&x.y[5]===x.y5&&x.current[5]===x.d5)],
    ["same_modes_widths",models.every(x=>x.carryW.at(-1)===1&&x.carryZ.at(-1)===0&&x.carryY.at(-1)===0&&x.w.length===11&&x.z.length===12&&x.y.length===12&&x.current.length===12)],
    ["all_physical_ports",models.every(x=>{
      const extract=c=>[c.slice(1,6),[1,2,3,4,5].map(i=>c[c.length-1-i])];
      return JSON.stringify(extract(x.carryW))===JSON.stringify([[1,x.a,1,1,0],[x.a,1,0,0,x.k]])&&
        JSON.stringify(extract(x.carryZ))===JSON.stringify([[0,0,0,0,1],[0,0,0,1,x.u]])&&
        JSON.stringify(extract(x.carryY))===JSON.stringify([[0,1,1,0,0],[1,1,0,0,1-x.u]]);
    })]
  ].map(([name,pass])=>({name,pass}));
  return {schema:"p196.residual100.local-coupling-diagnostic.v1",status:tests.every(x=>x.pass)?"PASS_LOCAL_EQUATIONS_ONLY":"FINDING",
    passed:original.passed+tests.length,failed:original.failed+tests.filter(x=>!x.pass).length,
    initial_checks:original.checks,initial_profiles:original.cases,checks:tests,
    sixth_profiles:rows,width10_profiles:ten,width11_necessary_profiles:eleven,width11_full_admissible_models:models,
    qualification:"Finite new decimal-cell equations and hypothetical admissible rows only. These models are not claims of occurrence in orbit 196. No original FwdW3 graph, accepted proof, native tool, or orbit computation is executed.",
    native_actions:0,accepted_proof_replays:0,orbit196_queries:0,global_graph_recomputations:0};
}
if(typeof module!=="undefined")module.exports=run;
if(typeof require!=="undefined"&&require.main===module){const fs=require("fs");const r=run(fs.readFileSync(process.argv[2],"utf8"));process.stdout.write(JSON.stringify(r,null,2)+"\n");process.exitCode=r.failed?1:0;}
