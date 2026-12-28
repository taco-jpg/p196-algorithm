function resolve(I){
 const {H}=new Function(I.hashAndParser+";return{H};")();
 const checks=[],add=(name,pass,evidence)=>{checks.push({name,pass:!!pass,evidence});if(!pass)throw Error(name);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const [name,x]of Object.entries(I.artifacts)){const p=H.textPin(x.raw);add("Exact whole "+name,["bytes","sha256","git_blob"].every(k=>p[k]===x.pin[k]),p);}
 const prior=JSON.parse(I.artifacts.priorReport.raw),input=JSON.parse(I.artifacts.priorInput.raw);
 add("Exactly one unresolved prior clause",prior.failures.length===1&&prior.failures[0].name===I.target.name+" counterexample clause 1",prior.failures);
 add("Same source and audit",input.artifacts.source.raw===I.artifacts.source.raw&&input.artifacts.audit.raw===I.artifacts.audit.raw,null);
 add("Five original contracts and original source calls retained",prior.scalarResults.length===5&&prior.calls.length===10&&prior.summary.typedSourceOperands===69&&prior.summary.auditOperands===17,prior.summary);
 const contract=prior.scalarResults.find(x=>x.name===I.target.name),c=contract.cases[I.target.caseIndex];
 add("Exact failed clause inputs",eq(c.rows,I.target.expectedRows)&&eq(c.variables,I.target.variables)&&!c.pass&&c.contradiction===null,c);
 const gcd=(a,b)=>b===0?Math.abs(a):gcd(b,a%b);
 function normal(v){let d=0;for(const x of v.slice(0,-1))d=gcd(d,x);if(d<=1)return v.slice();return v.map((x,i)=>i===v.length-1?Math.floor(x/d):x/d);}
 const rows=c.rows.map(x=>x.slice()),nodes=[];
 for(const s of I.target.steps){
  add(s.name+" source proof fact",I.artifacts.source.raw.includes(s.sourceFact),s.sourceFact);
  const raw=Array(rows[0].length).fill(0);
  for(const [index,scale]of s.terms){add(s.name+" valid nonnegative certificate operand "+index,Number.isSafeInteger(index)&&index>=0&&index<rows.length&&Number.isSafeInteger(scale)&&scale>=0,{index,scale});rows[index].forEach((x,i)=>raw[i]+=x*scale);}
  const normalized=normal(raw);add(s.name+" exact affine identity and Nat rounding",eq(normalized,s.expect),{raw,normalized,terms:s.terms});
  const index=rows.length;rows.push(normalized);nodes.push({index,name:s.name,raw,normalized,terms:s.terms});
 }
 add("Exact negative constant contradiction",eq(rows.at(-1),[0,0,0,0,-1]),rows.at(-1));
 add("No source or audit mutation",I.diagnosis.sourceChanges===0&&I.diagnosis.oldSuiteReplays===0,null);
 return{schema:"reviewer387-high-exit17-one-clause-resolution-report-v1",status:"TARGETED_CERTIFICATE_PASS",checks,diagnosis:I.diagnosis,target:I.target.name,caseIndex:I.target.caseIndex,certificate:{variables:c.variables,premises:c.rows,nodes,contradiction:rows.length-1},summary:{checks:checks.length,sourceChanges:0,auditChanges:0,priorChecksReexecuted:0,newClauses:1,sourceAlignedDerivedSteps:nodes.length,native:null}};
}
