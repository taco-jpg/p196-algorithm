function checkNewScalarFacts() {
  const checks=[], cases=[];
  function run(name,variables,antecedent,conclusion) {
    let assignments=0, antecedents=0; const failures=[], witnesses=[];
    function visit(i,v) {
      if(i===variables.length) {
        assignments++;
        if(antecedent(v)) {
          antecedents++; const pass=!!conclusion(v);
          const item={...v,pass}; witnesses.push(item);
          if(!pass) failures.push(item);
        }
        return;
      }
      const [key,values]=variables[i];
      for(const value of values) visit(i+1,{...v,[key]:value});
    }
    visit(0,{});
    checks.push({name,assignments,antecedents,failures:failures.length,pass:failures.length===0});
    cases.push({name,witnesses,failures});
  }
  const bit=[0,1], digitSum=Array.from({length:19},(_,i)=>i);
  const ng=(x,lo,hi,y,l,h)=>x<=18 && l<=1 && h<=1 &&
    l===Math.floor((x+lo)/10) && hi===Math.floor((x+h)/10) &&
    y+10*(l+hi)===2*x+lo+h;
  run("ng_one_one_zero_ten",[["x",digitSum],["t",bit],["l",bit],["h",bit]],
    v=>ng(v.x,1,1,10*v.t,v.l,v.h),
    v=>v.x===9+5*v.t && v.l===1 && v.h===1);
  run("ng_one_one_fourteen",[["x",digitSum],["l",bit],["h",bit]],
    v=>ng(v.x,1,1,14,v.l,v.h),
    v=>v.x===16 && v.l===1 && v.h===1);
  run("growing_five_seven_second",[["x",digitSum],["l",bit],["h",bit],["j",bit]],
    v=>v.l===Math.floor((v.x+1)/10) && v.h===Math.floor((v.x+v.j)/10) &&
      (v.x+1)%10+(14+v.h)%10===7,
    v=>v.x===2+9*v.l && v.h===v.l);
  run("growing_five_seven_third",[["x",digitSum],["l",bit],["a",bit],["h",bit],["j",bit],["z",bit]],
    v=>v.l===Math.floor((v.x+v.a)/10) && v.h===Math.floor((v.x+v.j)/10) &&
      (v.x+v.a)%10+(2+9*v.a+v.h)%10===9+v.z,
    v=>v.x===7+v.z+9*v.l && v.h===v.l);
  run("delayed_two_eleven_at_most_three",[["a",bit],["c",bit]],
    _v=>true, v=>(2+9*v.a+v.c)%10<=3);
  return {
    schema:"p196-new-scalar-diagnostic-v1",
    scope:"Only the five new scalar statements; no accepted donor statement is enumerated.",
    executions:1,
    assignments:checks.reduce((n,c)=>n+c.assignments,0),
    antecedents:checks.reduce((n,c)=>n+c.antecedents,0),
    failures:checks.reduce((n,c)=>n+c.failures,0),
    checks,cases,
    native_acceptance:false,
    proof_or_orbit_census:false
  };
}
