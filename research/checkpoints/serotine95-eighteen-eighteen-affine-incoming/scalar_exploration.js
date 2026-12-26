function exploreEighteenAffineThird() {
  const cases = [], failures = [];
  let tested = 0;
  for (let x=0;x<=18;x++) for (let a=0;a<=1;a++)
    for (let z=0;z<=1;z++) for (let f=0;f<=1;f++) for (let v=0;v<=1;v++) {
      tested++;
      const premise = a===Math.floor(x/10) && 0===Math.floor((x+z)/10)
        && 2+f+9*v+10*a===2*x+z;
      if (!premise) continue;
      const row={x,a,z,f,v}; cases.push(row);
      if (!(x===1+4*v+f*v && a===0 && z+2*f*v===f+v)) failures.push(row);
    }
  return {schema:"p196-new-scalar-exploration-v1",status:"COMPUTATIONAL_EVIDENCE_ONLY",
    predicate:"NgCell x 0 0 (2+f+9*v) a z",
    bounds:{x:[0,18],a:[0,1],z:[0,1],f:[0,1],v:[0,1]},
    tested, satisfying:cases.length, cases, failures,
    conclusion:"x=1+4*v+f*v, a=0, z+2*f*v=f+v",
    native_actions:0, original196_status:"UNDECIDED"};
}
