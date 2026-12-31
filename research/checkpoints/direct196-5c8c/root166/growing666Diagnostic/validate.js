return function validate(input,primary) {
"use strict";
const checks=[];
function check(name,ok,detail){checks.push({name,status:ok?"PASS":"FAIL",...(detail===undefined?{}:{detail})});}
function key(r){return JSON.stringify([r.q3,r.u,r.p,r.far,r.low,r.output]);}
function sorted(rows){return rows.map(key).sort();}
function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function equations(r){
 const p=r.p,f=[null,...r.far],c=[0,...r.low],q=[6,6,6,r.q3,10+r.u],errors=[];
 if(p[0]!==15||c[1]!==1)errors.push("p0/c1");
 if(p.slice(1).some(x=>!Number.isInteger(x)||x<0||x>18))errors.push("source domain");
 if(r.far.some(x=>x!==0&&x!==1)||![9,14].includes(r.q3)||![0,1].includes(r.u))errors.push("bit/output domain");
 for(let i=1;i<=4;i++){
  if(f[i]!==Math.floor((p[i]+f[i+1])/10))errors.push("reverse"+i);
  if(c[i+1]!==Math.floor((p[i]+c[i])/10))errors.push("forward"+i);
  if((p[i]+c[i])%10+(p[i-1]+f[i])%10!==q[i])errors.push("emission"+i);
 }
 if(!same(r.output,q))errors.push("output record");
 return errors;
}
const oracle=[];
for(let f1=0;f1<=1;f1++)for(let f2=0;f2<=1;f2++)for(let f3=0;f3<=1;f3++)for(let f4=0;f4<=1;f4++)for(let f5=0;f5<=1;f5++)
for(let p1=0;p1<=18;p1++){
 if(f1!==Math.floor((p1+f2)/10)||(p1+1)%10+(15+f1)%10!==6)continue;
 const c2=Math.floor((p1+1)/10);
 for(let p2=0;p2<=18;p2++){
  if(f2!==Math.floor((p2+f3)/10)||(p2+c2)%10+(p1+f2)%10!==6)continue;
  const c3=Math.floor((p2+c2)/10);
  for(let p3=0;p3<=18;p3++){
   const q3=(p3+c3)%10+(p2+f3)%10;
   if(f3!==Math.floor((p3+f4)/10)||![9,14].includes(q3))continue;
   const c4=Math.floor((p3+c3)/10);
   for(let p4=0;p4<=18;p4++){
    const out4=(p4+c4)%10+(p3+f4)%10;
    if(f4!==Math.floor((p4+f5)/10)||![10,11].includes(out4))continue;
    oracle.push({q3,u:out4-10,p:[15,p1,p2,p3,p4],far:[f1,f2,f3,f4,f5],low:[1,c2,c3,c4,Math.floor((p4+c4)/10)],output:[6,6,6,q3,out4]});
   }
  }
 }
}
const parameterized=[];
for(let k=0;k<=1;k++)for(let u=0;u<=1;u++)for(let a=0;a<=1;a++)for(let b=a;b<=1;b++)for(let c=0;c<=1;c++)for(let d=0;d<=1;d++)for(let e=0;e<=1;e++){
 const r={q3:9+5*k,u,p:[15,9*a,6+9*b,3+5*k+9*c,7-5*k+u+9*d],far:[a,b,c,d,e],low:[1,a,b,c,d],output:[6,6,6,9+5*k,10+u]};
 parameterized.push({parameters:{k,u,a,b,c,d,e},row:r});
}
check("fixed specified input",input.source_column_max===18&&input.p0===15&&input.c1===1&&same(input.q3,[9,14])&&same(input.u,[0,1]));
check("reverse-derived exhaustive domain19^4 times2",primary.visited===19**4*2);
check("primary profiles unique",new Set(primary.rows.map(key)).size===primary.rows.length);
check("all primary records satisfy every original equation",primary.rows.every(r=>equations(r).length===0),primary.rows.flatMap(r=>equations(r).map(error=>({r,error}))));
check("all seven proposed necessary claims hold",primary.checks.length===7&&primary.checks.every(c=>c.status==="PASS"));
check("independent all-five-bits-first search agrees",same(sorted(oracle),sorted(primary.rows)),{primary:primary.rows.length,oracle:oracle.length});
check("exact local profile count96",primary.rows.length===96&&oracle.length===96);
check("all parameterized rows satisfy original equations",parameterized.every(x=>equations(x.row).length===0));
check("parameterization covers exactly complete row set",same(sorted(parameterized.map(x=>x.row)),sorted(primary.rows)));
check("parameterization itself injective",new Set(parameterized.map(x=>key(x.row))).size===96);
check("far and forward carry correlation",primary.rows.every(r=>same(r.low,[1,...r.far.slice(0,4)])));
check("first reverse carry bounded by second",primary.rows.every(r=>r.far[0]<=r.far[1]));
check("24 profiles in each q3/u cell",[9,14].every(q=>[0,1].every(u=>primary.rows.filter(r=>r.q3===q&&r.u===u).length===24)));
check("each of48 source prefixes retains both f5 values",primary.families.length===48&&primary.families.every(f=>f.profiles.length===2&&same(f.profiles.map(p=>p.far[4]).sort(),[0,1])));
const summary=[9,14].flatMap(q3=>[0,1].map(u=>({q3,u,profiles:primary.rows.filter(r=>r.q3===q3&&r.u===u).length,source_prefixes:primary.families.filter(r=>r.q3===q3&&r.u===u).length})));
return {schema:"p196-growing666-independent-local-validation-v1",status:checks.every(c=>c.status==="PASS")?"PASS_LOCAL_CLASSIFICATION":"FAIL_LOCAL_CLASSIFICATION",checks,counts:{total:checks.length,passed:checks.filter(c=>c.status==="PASS").length,failed:checks.filter(c=>c.status==="FAIL").length},primary_proposed_checks:primary.checks.length,summary,parameterization:{parameters:"k,u,a,b,c,d,e in{0,1}; a<=b",q3:"9+5*k",p:"[15,9*a,6+9*b,3+5*k+9*c,7-5*k+u+9*d]",far:"[a,b,c,d,e]",low_c1_through_c5:"[1,a,b,c,d]",complete_only_for:"The exact bounded local equations and source/carry domains supplied, without a common physical word or actual orbit occurrence."},independent_rows:oracle,parameterized_rows:parameterized,qualifications:{native:0,provider_proofs:0,old_graphs:0,orbit_experiments:0,physical_lifts_proved:0}};
};