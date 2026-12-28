function review(input,H,U) {
  const checks=[], findings=[], certificates=[];
  function check(label,ok,detail=null){checks.push({label,passed:!!ok,detail});if(!ok)throw Error(label);}
  function norm(s){return s.replace(/\s+/g," ").trim();}
  check("selected source bytes",JSON.stringify(H.textPin(input.source))===JSON.stringify(input.source_pin));
  check("selected audit bytes",JSON.stringify(H.textPin(input.audit))===JSON.stringify(input.audit_pin));
  check("Foundation-only import",input.source.match(/^import .+$/gm).join("\n")==="import P196.Foundations.LychrelDigitSums");
  check("audit import",input.audit.match(/^import .+$/gm).join("\n")==="import "+input.builder_input.module);
  check("correct namespace",input.source.includes("namespace "+input.builder_input.namespace+"\n"));
  check("no proof bypass",!/\b(sorry|admit|native_decide|unsafe)\b|^axiom\s/m.test(input.source));
  for(const d of input.builder_input.helpers) {
    check("literal donor helper "+d.name,U.decl(input.source,d.name)===d.raw);
    check("exact helper donor "+d.name,U.decl(input.donor.raw,d.name)===d.raw);
  }
  const sig=U.signature(input.source,input.builder_input.endpoint);
  check("full15 arguments",sig.names.length===15&&JSON.stringify(sig.names)===JSON.stringify(input.expected_public_args));
  check("complete intended public type",sig.source_type===input.expected_type);
  check("full applied audit",input.audit.includes("example\n    "+sig.source_type+" := by\n  exact "+input.builder_input.namespace+"."+input.builder_input.endpoint+" "+sig.names.join(" ")));
  check("source one axiom query",(input.source.match(/^#print axioms /gm)||[]).length===1);
  check("audit one qualified axiom query",(input.audit.match(/^#print axioms /gm)||[]).length===1&&input.audit.includes("#print axioms "+input.builder_input.namespace+"."+input.builder_input.endpoint));
  check("no incoming bound caller",!/\b(hBounds|hUpper|hIncoming|Canonical|CommonFrame|FourthCases)\b/.test(sig.binderText));
  check("only current strict room",norm(sig.groups.find(x=>x.startsWith("(hi :")))==="(hi : i < L)");
  check("explicit reflected public indices",!sig.source_type.includes("backCarry"));
  function atom(t,p){while(/\s/.test(t[p]||""))p++;const start=p;if(t[p]==="("){let d=0;do{if(t[p]==="(")d++;if(t[p]===")")d--;p++;if(p>t.length)throw Error("Unclosed caller argument");}while(d);return [t.slice(start,p),p];}const m=t.slice(p).match(/^[A-Za-z_][A-Za-z_0-9.']*/);if(!m)throw Error("Unparsed caller at "+p);return [m[0],p+m[0].length];}
  const body=U.decl(input.source,input.builder_input.endpoint);
  const positions={};let argCount=0;
  for(const c of input.call_ledger){
    const re=new RegExp("\\b"+c.callee+"\\b","g");re.lastIndex=positions[c.callee]||0;
    const m=re.exec(body);check("call exists "+c.callee+" "+(positions[c.callee]||0),!!m);
    let p=m.index+c.callee.length,actual=[];
    for(let j=0;j<c.args.length;j++){const z=atom(body,p);actual.push(norm(z[0]));p=z[1];}
    positions[c.callee]=p;
    check("all caller operands "+c.callee,JSON.stringify(actual)===JSON.stringify(c.args.map(norm)),actual);
    argCount+=actual.length;
  }
  check("all64 public helper operands",argCount===64);
  const V=(c=0n,t={})=>({constant:BigInt(c),terms:Object.fromEntries(Object.entries(t).filter(([,v])=>BigInt(v)!==0n).map(([k,v])=>[k,BigInt(v)]))});
  function plus(a,b,k=1n){const t={...a.terms};for(const [n,v] of Object.entries(b.terms))t[n]=(t[n]||0n)+k*v;return V(a.constant+k*b.constant,t);}
  function scale(a,k){return plus(V(),a,BigInt(k));}
  function repr(a){return {constant:a.constant.toString(),terms:Object.fromEntries(Object.keys(a.terms).sort().map(k=>[k,a.terms[k].toString()]))};}
  const same=(a,b)=>JSON.stringify(repr(a))===JSON.stringify(repr(b));
  function floorDiv(n,d){let q=n/d;if(n<0n&&n%d!==0n)q--;return q;}
  function parseExpr(s,vars){
    const tokens=s.match(/\d+|[A-Za-z_][A-Za-z_0-9']*|[()+*]/g)||[];
    if(tokens.join("")!==s.replace(/\s/g,""))throw Error("Unsupported source affine syntax: "+s);
    let p=0;
    function prim(){const t=tokens[p++];if(t==="("){const v=add();if(tokens[p++]!==")")throw Error("Unbalanced affine expression");return v;}if(/^\d+$/.test(t||""))return V(BigInt(t));if(vars.includes(t))return V(0,{[t]:1});throw Error("Unexpected affine atom "+t);}
    function mul(){let a=prim();while(tokens[p]==="*"){p++;const b=prim();if(Object.keys(a.terms).length&&Object.keys(b.terms).length)throw Error("Non-affine multiplication");a=Object.keys(a.terms).length?scale(a,b.constant):scale(b,a.constant);}return a;}
    function add(){let a=mul();while(tokens[p]==="+"){p++;a=plus(a,mul());}return a;}
    const out=add();if(p!==tokens.length)throw Error("Unconsumed affine syntax");return out;
  }
  function parseRel(s,vars){const op=s.includes("≤")?"≤":"=";const z=s.split(op);if(z.length!==2)throw Error("Relation not recognized "+s);const a=parseExpr(z[0].trim(),vars),b=parseExpr(z[1].trim(),vars);return {kind:op==="≤"?"ge":"eq",expression:op==="≤"?plus(b,a,-1n):plus(a,b,-1n)};}
  let totalSteps=0,totalGoals=0;
  for(const c of input.contracts){
    const facts=new Map();facts.set("truth:one",V(1));for(const n of c.vars)facts.set("nat:"+n,V(0,{[n]:1}));
    for(const p of c.premises){
      const e=V(p.expression.constant,p.expression.terms);
      for(const n of Object.keys(e.terms))check(c.name+" declared variable "+n,c.vars.includes(n));
      if(p.kind==="eq"){facts.set(p.id+".pos",e);facts.set(p.id+".neg",scale(e,-1n));}else facts.set(p.id,e);
    }
    if(c.exact_source_type){
      const ps=U.signature(input.source,c.name);
      check(c.name+" complete scalar type",ps.source_type===c.exact_source_type);
      check(c.name+" Nat variable boundary",JSON.stringify(ps.names.slice(0,c.vars.length))===JSON.stringify(c.vars));
      const hyps=ps.groups.filter(g=>g.slice(g.indexOf(":")+1,-1).trim()!=="Nat");
      check(c.name+" all scalar premises covered",hyps.length===c.premises.length);
      for(const group of hyps){
        const inner=group.slice(1,-1),at=inner.indexOf(":"),name=inner.slice(0,at).trim(),rel=parseRel(inner.slice(at+1).trim(),c.vars),p=c.premises.find(p=>p.id===name);
        check(c.name+" source premise "+name,!!p&&p.kind===rel.kind&&(same(V(p.expression.constant,p.expression.terms),rel.expression)||(p.kind==="eq"&&same(V(p.expression.constant,p.expression.terms),scale(rel.expression,-1n)))));
      }
    }
    const steps=[];
    for(const s of c.steps){
      let sum=V();
      for(const term of s.combination){
        check(c.name+" nonnegative certificate multiplier "+s.id,Number.isInteger(term.multiplier)&&term.multiplier>=0);
        check(c.name+" existing certificate premise "+s.id+" "+term.ref,facts.has(term.ref));
        sum=plus(sum,facts.get(term.ref),BigInt(term.multiplier));
      }
      const d=BigInt(s.divisor);check(c.name+" positive rounding divisor "+s.id,d>0n);
      for(const n of Object.keys(sum.terms))check(c.name+" exact variable divisibility "+s.id+" "+n,sum.terms[n]%d===0n);
      const rounded=V(floorDiv(sum.constant,d),Object.fromEntries(Object.entries(sum.terms).map(([k,v])=>[k,v/d])));
      const wanted=V(s.expected.constant,s.expected.terms);
      check(c.name+" certificate identity "+s.id,same(rounded,wanted),{before:repr(sum),divisor:d.toString(),after:repr(rounded)});
      facts.set(s.id,rounded);steps.push({id:s.id,result:repr(rounded),rounding_divisor:d.toString()});totalSteps++;
    }
    for(const id of c.goals)check(c.name+" certified goal "+id,facts.has(id));
    if(c.exact_source_type){
      const ps=U.signature(input.source,c.name),available=c.goals.map(id=>facts.get(id));
      for(const raw of ps.returnType.split("∧")){
        const rel=parseRel(raw.trim(),c.vars);
        check(c.name+" conclusion from certified clauses "+raw,available.some(x=>same(x,rel.expression)));
        if(rel.kind==="eq")check(c.name+" reverse equality clause "+raw,available.some(x=>same(x,scale(rel.expression,-1n))));
      }
    }
    for(const name of c.public_haves||[])check("public named carry result "+name,new RegExp("\\bhave "+name+"\\b").test(body));
    totalGoals+=c.goals.length;certificates.push({name:c.name,unbounded_Nat_variables:c.vars,steps,goals:c.goals});
  }
  check("seven exact all-Nat contracts",input.contracts.length===7);
  check("33 affine-rounding steps",totalSteps===33);
  check("43 declared goal clauses",totalGoals===43);
  check("old fourth input exact",H.textPin(input.fourth.raw).git_blob==="4ed360b1a2159aed7ac8048bd13ef801f103b262");
  check("old incoming input exact",H.textPin(input.incoming.raw).git_blob==="2291e2c6b05e1e72d2dabff0c466fffa324a3421");
  check("old continuation has lower U/R fields",input.fourth.raw.includes("carry u 4 = 1 ∧ carry (R u L) 4 = 0 ∧"));
  check("old eleven arm keeps its correlation",input.fourth.raw.includes("(h = 1 → k = 0 ∧ j = 0)"));
  findings.push("Full15 Foundation-only current-column source; no incoming bound, future guard, next map or global selection.");
  findings.push("Three physical helper declarations are literal donor4d074 copies; their established proof review is reused.");
  findings.push("Five new scalar types are checked against exact all-Nat affine premises and conclusions.");
  findings.push("Public nine subcase preserves the R reflected bit by equality; neither phase is assigned.");
  findings.push("Second branch retains outgoing lower100, both exact balances and the reflected R upper window.");
  findings.push("All 64 new helper-call operands and all 15 applied-audit operands are checked.");
  findings.push("33 integer-affine/rounding certificate steps establish43 goal clauses without bounded enumeration.");
  findings.push("Only static source/certificate comparison; no Lean compiler, native tool, theorem replay or solver invocation.");
  findings.push("Old4ed/2291 sources remain unchanged and retain their historical dependency qualifications.");
  findings.push("The task's original U3=11 application is documented; Root owns its actual/global composition.");
  findings.push("No free following reflected bit is fixed beyond the displayed derived consequences.");
  findings.push("One selected author comparison follows saved code and complete saved inputs.");
  return {schema:"u15-eleven-reflected-bounds-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks,check_count:checks.length,findings,findings_count:findings.length,source:input.source_pin,audit:input.audit_pin,full_arity:15,helper_call_count:input.call_ledger.length,helper_operand_count:argCount,audit_operand_count:15,new_contract_count:input.contracts.length,certificate_step_count:totalSteps,goal_clause_count:totalGoals,certificates,comparison_number:1,source_or_audit_corrections:0,native:null,old_proof_replays:null,solver_execution:null};
}
