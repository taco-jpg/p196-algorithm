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

function runPreviousNineMixedZeroArithmetic(I) { const r=runLinearAuthor(I); return {...r,schema:'p196-previous-nine-mixed-zero-allnat-v1',scope:I.scope,source:I.source,old_cases_executed:false}; }
