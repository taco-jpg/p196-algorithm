function runLinearAuthor(input){
 const {T}=new Function(input.engine+input.parser+"return {T};")();
 const checks=[],ck=(label,ok,detail)=>{if(!ok)throw Error(label+" "+JSON.stringify(detail));checks.push({label,pass:true,...detail});};
 const X={strip:T.strip,split(s,op){const p=T.split(s,op);if(p.length<2)throw Error("Missing top-level "+op);return[p[0],p.slice(1).join(" "+op+" ")];}};
 const alg=new Function("X",input.linearCore+"return {arith,formula,dnfJoin,asDNF,constantPoly,canonicalPolys,showPoly,proveInfeasible};")(X);
 const proofs=[];
 for(const c of input.cases){
  const vars=[...new Set([...c.positive,c.target].flatMap(s=>s.match(/[A-Za-z_][A-Za-z0-9_]*/g)||[]))].sort();
  let clauses=[[]];for(const p of c.positive)clauses=alg.dnfJoin(clauses,alg.asDNF(alg.formula(p,vars),true));clauses=alg.dnfJoin(clauses,alg.asDNF(alg.formula(c.target,vars),false));
  const bits=c.bits||[];for(const bit of bits)ck(c.id+".binary_bound."+bit,c.positive.includes(bit+"≤1"),{});
  let cases=[{}];for(const bit of bits)cases=cases.flatMap(p=>[{...p,[bit]:0},{...p,[bit]:1}]);
  const naturals=vars.map((_,i)=>{const p=alg.constantPoly(vars,0);p[i]=1n;return p;});const runs=[];
  for(const choice of cases)for(let ci=0;ci<clauses.length;ci++){
   const raw=[...naturals,...clauses[ci]].map(p=>{const r=p.slice();for(const[v,val]of Object.entries(choice)){const j=vars.indexOf(v);r[r.length-1]+=r[j]*BigInt(val);r[j]=0n;}return r;});
   const proof=alg.proveInfeasible(raw,vars);
   ck(c.id+"."+runs.length,proof.proved,{binary_case:choice,clause:ci});
   runs.push({binary_case:choice,clause:ci,initial:alg.canonicalPolys(raw).map(p=>alg.showPoly(p,vars)),...proof});
  }
  proofs.push({...c,variables:vars,runs});
 }
 return{schema:"p196-root370-new-one-five-two-linear-author",status:"PASS_EXACT_INTEGER_IMPLICATION_CHECKS_NOT_NATIVE",checks,proofs,implications:proofs.length,counterexample_clauses:proofs.reduce((n,p)=>n+p.runs.length,0),native:0};
}

function runGrowingOneFreeArithmetic(input) {
  const {T}=new Function(input.engine+input.parser+"return {T};")();
  const seen=new Map(),compositions=[];
  for(const c of input.cases) {
    for(const d of c.derived_premises||[]) {
      const prior=seen.get(d.source);if(!prior)throw Error("dependency must precede "+c.id);
      const parts=T.split(T.strip(prior.target),"∧");
      if(!d.facts.every(x=>parts.includes(x)))throw Error("derived target mismatch "+c.id);
      if(!prior.positive.every(x=>c.positive.includes(x)))throw Error("missing original premise "+c.id);
      if(!c.positive.every(x=>prior.positive.includes(x)||d.facts.includes(x)))throw Error("new caller premise "+c.id);
      compositions.push({case:c.id,source:d.source,facts:d.facts,original_context_preserved:true});
    }
    seen.set(c.id,c);
  }
  const r=runLinearAuthor(input);
  return {...r,schema:"p196-growing-one-free-future-allnat-author-v1",
    scope:input.scope,compositions,old_cases_executed:false};
}
