"use strict";
function verifyNongrowingPrefixes(source,types,audit,cases) {
 const checks=[],check=(name,pass,detail)=>{checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function options(y,l,h) {const out=[];for(let nl=0;nl<2;nl++)for(let nh=0;nh<2;nh++){
  const two=y-l-nh+10*(nl+h);if(two<0||two%2)continue;const x=two/2;
  if(x>18||Math.floor((x+l)/10)!==nl||Math.floor((x+nh)/10)!==h)continue;
  if((x+l)%10+(x+nh)%10!==y)throw Error("exact scalar equation");out.push([x,nl,nh]);
 }return out;}
 check("Foundation-only import",eq(source.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
 check("ordinary source",!/\b(sorry|admit|axiom|native_decide|elab|unsafe|by_contra)\b/.test(source));
 check("two exact full headers",types.length===2&&types.every(t=>source.includes(t+" := by")));
 check("two exact full examples",types.every(t=>audit.includes(t.replace(/^theorem \w+/,"example")+" := by")));
 check("full ten argument interfaces",types.every(t=>[...t.matchAll(/\((\w+)\s*:/g)].length===10));
 check("original nextColumns preserved",types.every(t=>(t.match(/nextColumns/g)||[]).length===5));
 check("admissibility and width bound",types.every(t=>t.includes("(hq : Admissible L q) (hL : 5 ≤ L)")));
 check("nongrowth remains explicit",types.every(t=>t.includes("(hNG : carry q L = 0)")));
 check("nine private scalar helpers",cases.length===9);
 check("public endpoints exactly two",(source.match(/^theorem /gm)||[]).length===2);
 check("two axiom prints",(source.match(/^#print axioms /gm)||[]).length===2);
 check("no finite census source",!/\bList\.range\b|Fin\s+\d+/.test(source));
 check("accepted forward/reflected carry extraction",source.includes("folded_carry_transition q L i hi hq.2.2.2.1"));
 check("accepted folded emission extraction",source.includes("folded_emission_no_overflow q L i hi hq.2.2.2.1 hNG"));
 check("literal reflected index equality",source.includes("have hindex : L-1-i = L-(i+1) := by omega"));
 check("carry bounded at all positions",(source.match(/have hb := carry_bounded q L hq\.2\.2\.1/g)||[]).length===2);
 check("actual zero starting low cut",(source.match(/hNG \(by rfl\) \(by simpa only \[Nat\.sub_zero\] using hNG\) h0/g)||[]).length===2);
 check("two ninth-output alternatives retained",source.includes("(x = 4 ∧ nextLow = 0 ∧ nextHigh = 0) ∨ (x = 9 ∧ nextLow = 1 ∧ nextHigh = 0)"));
 check("following-zero contradiction used",source.includes("exact False.elim (cell_zero_one_zero (q 4)"));
 check("no canonical split or age assumption",types.every(t=>!/\bCanonical\b|\borbit\b|\bstep\b/.test(t)));
 const scalarChecks=cases.map(c=>{
  const start=source.indexOf("private theorem "+c.name+"\n");if(start<0)throw Error(c.name);
  const stop=source.indexOf("\nprivate theorem ",start+1);const part=source.slice(start,stop<0?undefined:stop);
  check("source scalar "+c.name,part.includes("(hLow : nextLow = (x+"+c.lo+")/10)")&&part.includes("(hHigh : "+c.hi+" = (x+nextHigh)/10)")&&part.includes("(hEmit : "+c.out+" = (x+"+c.lo+")%10+(x+nextHigh)%10)")&&(part.match(/rcases hHighCases/g)||[]).length===2);
  const actual=options(c.out,c.lo,c.hi);if(!eq(actual,c.solutions))throw Error("solution "+c.name);
  return {name:c.name,input:[c.out,c.lo,c.hi],solutions:actual,pass:true};
 });
 return {schema:"p196-two-nongrowing-prefix-source-static-and-scalar-v1",status:"PASS_NATIVE_PENDING",checks,scalarChecks,counts:{checks:checks.length,scalar_checks:9,pure_bit_leaves:36,public_arguments:[10,10]},scope:{larger_graph:false,native:false,actual196Membership:"NOT_ASSERTED"}};
}
