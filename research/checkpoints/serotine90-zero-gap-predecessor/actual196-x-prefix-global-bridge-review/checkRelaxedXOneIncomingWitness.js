function checkRelaxedXOneIncomingWitness() {
  "use strict";
  const checks=[];
  function requireFact(name,condition) {
    checks.push({name,pass:!!condition});
    if(!condition) throw new Error(name);
  }
  function same(a,b) { return JSON.stringify(a)===JSON.stringify(b); }
  function value(ds) {
    let total=0n,place=1n;
    for(const d of ds) { total+=BigInt(d)*place; place*=10n; }
    return total;
  }
  function digits(n) { return [...n.toString()].reverse().map(Number); }
  function reverse(n) { return BigInt([...n.toString()].reverse().join("")); }
  function paired(ds) { return ds.map((d,i)=>d+ds[ds.length-1-i]); }
  function foldedStep(q) {
    const carry=[0],out=[];
    for(let i=0;i<q.length;i++) {
      const z=q[i]+carry[i]; out.push(z%10); carry.push(Math.floor(z/10));
    }
    const actual=carry[q.length]===0?out:out.concat(carry[q.length]);
    return {carry,output_digits:actual,next_columns:paired(actual),next_width:actual.length};
  }
  const q=[5,2,16,5,2,4,16,12,0,0,12,16,4,2,5,16,2,5];
  const L=q.length;
  requireFact("positive width",L>0);
  requireFact("positive outer paired coefficient",q[0]>0);
  requireFact("all paired coefficients at most18",q.every(v=>Number.isInteger(v)&&0<=v&&v<=18));
  requireFact("complete paired symmetry",q.every((v,i)=>v===q[L-1-i]));
  requireFact("even fixed centre when present",q.every((v,i)=>i!==L-1-i||v%2===0));
  const d=new Array(L).fill(0);
  for(let i=0;i<L/2;i++){d[i]=Math.floor(q[i]/2);d[L-1-i]=q[i]-d[i];}
  requireFact("complete decimal digits bounded",d.every(v=>Number.isInteger(v)&&0<=v&&v<=9));
  requireFact("nonzero leading decimal digit",d[L-1]>0);
  requireFact("represented paired coefficients are literal q",same(paired(d),q));
  const n=value(d);
  const nReverse=reverse(n);
  const stepped=n+nReverse;
  const e=digits(stepped);
  const f=foldedStep(q);
  const X=paired(e);
  const target=[10,5,12,11,4,9,13,5,1];
  requireFact("positive predecessor",n>0n);
  requireFact("numeric predecessor has exact canonical digits",same(digits(n),d));
  requireFact("independent decimal step agrees with carry output",same(e,f.output_digits));
  requireFact("complete next paired word agrees",same(X,f.next_columns));
  requireFact("incoming transition is nongrowing",f.carry[L]===0&&e.length===L);
  requireFact("complete prescribed nine-prefix with ninth one",same(X.slice(0,9),target));
  requireFact("output canonical width at least12",e.length>=12);
  requireFact("ninth value is one, not the excluded zero",X[8]===1);
  requireFact("the X row itself grows",foldedStep(X).carry[X.length]===1);
  return {
    schema:"p196-root179-relaxed-x8-one-incoming-witness-v1",
    status:"EXACT_FINITE_ARITHMETIC_WITNESS_NOT_ACTUAL196_OR_LEAN_ACCEPTANCE",
    origin:"One explicitly constructed symmetric admissible predecessor; no exhaustive search or orbit196 membership test",
    scope:{predecessor_width:L,output_width:e.length,prefix_length:9},
    predecessor:{decimal:n.toString(),reverse_decimal:nReverse.toString(),digits_least_first:d,paired_columns:q,carry:f.carry},
    output:{decimal:stepped.toString(),digits_least_first:e,paired_columns:X,prefix9:target,outgoing_carry:foldedStep(X).carry},
    limitations:{
      orbit196_membership:null,
      global_first_hit_frame:null,
      full_actual24_history:null,
      all_three_nongrowing_future_rows:null,
      old_zero_ray_hypotheses:null,
      actual196_counterexample:false,
      original196_resolution:false,
      lean_invocations:0,
      native_verifier_invocations:0
    },
    checks
  };
}
