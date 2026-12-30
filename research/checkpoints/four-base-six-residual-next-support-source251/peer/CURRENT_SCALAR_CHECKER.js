function independentlyCheck251Scalar() {
  const rows=[];
  const implies=(p,q)=>!p||q;
  const inSet=(v,a)=>a.includes(v);
  for(let u=5;u<=16;u++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){
    const t=(u+1)%10+(u+a)%10;
    const r=(t+1)%10+(t+b)%10;
    const s=r%10+(r+c)%10;
    const q=8+4*Math.floor((u+a)/10)+2*Math.floor((t+b)/10)+Math.floor((r+c)/10);
    const admissibleBoundary=implies(u===5,a===1)&&implies(u===16,a===0);
    const obligations=[
      implies(q===8,u===9&&t===9&&r===9&&s===18&&a===0&&b===0&&c===0),
      implies(q===9,u===9&&t===9&&r===9&&s===9&&a===0&&b===0&&c===1),
      implies(q===10,inSet(u,[5,6,9])),
      implies(q===11,inSet(u,[6,7,8])),
      implies(q===12,inSet(u,[9,10,11,14])),
      implies(q===13,inSet(u,[11,12,13,14])),
      implies(q===14,inSet(u,[14,15,16])),
      implies(u===5,q===10&&t===12&&r===5+b&&s===10+2*b+c&&a===1),
      implies(u===6&&q===10,t===13+a&&r===7+2*a+b&&r+c<10&&s===2*r+c),
      implies(u===9&&q===10,t===9&&r===0&&s===c&&a===0&&b===1),
      implies(u===16,q===14&&t===13&&r===7+b&&s===14+2*b+c&&a===0),
      implies(s===18,inSet(q,[8,10,12]))
    ];
    rows.push({u,a,b,c,t,r,q,s,boundary_hypotheses_hold:admissibleBoundary,
      twelve_conclusions:obligations,closed_implication_valid:!admissibleBoundary||obligations.every(Boolean)});
  }
  return {schema:"p196-source251-independent-current-closed-arithmetic-v1",
    description:"Independent evaluator of the twelve new scalar conclusions under the two actual phase-boundary bit implications. This executes no Lean proof and asserts no trajectory or orbit membership.",
    cases:rows.length,compatible_boundary_rows:rows.filter(x=>x.boundary_hypotheses_hold).length,
    pass:rows.filter(x=>x.closed_implication_valid).length,fail:rows.filter(x=>!x.closed_implication_valid).length,rows,
    old_scalar_and_author_suites_executed:false};
}
