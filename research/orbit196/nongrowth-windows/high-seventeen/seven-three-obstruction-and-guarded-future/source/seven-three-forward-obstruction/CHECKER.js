function checkSevenThreeForward(input){
 const {H,U,T}=new Function(input.engine+input.parser+"return{H,U,T};")(),checks=[],projections=[];
 const ck=(id,b)=>{if(!b)throw Error(id);checks.push({id,status:"PASS"});};
 const norm=s=>T.compact(T.strip(s)),s=input.source,a=input.audit,m=input.metadata;
 ck("source.pin",H.textPin(s).git_blob===m.source.git_blob);
 ck("audit.pin",H.textPin(a).git_blob===m.audit.git_blob);
 ck("Foundation.only",JSON.stringify(s.match(/^import .+$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]));
 const clean=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("no.unchecked.holes",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(clean));
 for(const n of ["back_bit","growing_balance","nongrowing_balance","column_constraints"])ck("literal.physical.helper."+n,U.decl(s,n)===U.decl(input.helperParent,n));
 const bodies={};
 for(const p of m.publics){
  const z=U.signature(s,p.name),body=U.decl(s,p.name);bodies[p.name]=body;
  ck(p.name+".arity",z.names.length===p.arity&&new Set(z.names).size===p.arity);
  ck(p.name+".header",z.header===p.header);
  ck(p.name+".literal.audit",a.includes(z.header.replace("theorem "+p.name,"example")+" := by\n  exact "+m.module+"."+p.name+" "+z.names.join(" ")));
  ck(p.name+".source.axioms",s.includes("#print axioms "+p.name));
  ck(p.name+".audit.axioms",a.includes("#print axioms "+m.module+"."+p.name));
  ck(p.name+".no.broad.omega",!body.includes("omega"));
  ck(p.name+".no.extra.guard",!/Guard|Palindrome|False/.test(z.binderText));
 }
 const env={},col=U.signature(s,"column_constraints").returnType;
 for(const [v,q,L]of[["hCol","q","L"],["hKCol","k","N"],["hJCol","j","N"],["hCCol","c","N"],["hBCol","b","N"],["hFCol","f","N"],["hACol","a","(N+1)"],["hECol","e","(N+2)"]])env[v]=col.replace(/\bq\b/g,q).replace(/\bL\b/g,L);
 const maps={
 matched_three_lower_scalar:{public:m.publics[0].name,args:{m:"q i",k:"w i",h:"h",mn:"carry q (i+1)",mb:"backCarry q L i"}},
 zero_back_k_lower:{row:"kRow",public:m.publics[1].name,args:{k:"k i",j:"j i",kn:"carry k (i+1)",kb:"backCarry k N (i+1)"}},
 zero_back_j_nine:{row:"jRow",public:m.publics[1].name,args:{j:"j i",c:"c i",jn:"carry j (i+1)",jb:"backCarry j N (i+1)",cb:"backCarry c N (i+1)"}},
 zero_back_c_nine:{row:"cRow",public:m.publics[1].name,args:{c:"c i",b:"b i",cn:"carry c (i+1)",cb:"backCarry c N (i+1)"}},
 zero_back_b_eighteen:{row:"bRow",public:m.publics[1].name,args:{b:"b i",f:"f i",bn:"carry b (i+1)",bb:"backCarry b N (i+1)"}},
 three_previous_f_twelve:{row:"fRow",public:m.publics[2].name,args:{f:"f i",a:"a i",fn:"carry f (i+1)",fb:"backCarry f N i",fbn:"backCarry f N (i+1)"}},
 four_previous_a_seven:{row:"aRow",public:m.publics[2].name,args:{a:"a i",e:"e i",an:"carry a (i+1)",ab:"backCarry a (N+1) i",abn:"backCarry a (N+1) (i+1)"}},
 twelve_previous_e_ten:{row:"eRow",public:m.publics[2].name,args:{e:"e i",d:"d i",en:"carry e (i+1)",eb:"backCarry e (N+2) i",ebn:"backCarry e (N+2) (i+1)"}}
 };
 ck("exact.eight.scalar.cases",input.linearInput.cases.length===8);
 for(const c of input.linearInput.cases){
  const z=U.signature(s,c.id),pos=z.groups.map(g=>g.slice(g.indexOf(":")+1,-1).trim()).filter(t=>t!=="Nat"),map=maps[c.id];
  ck(c.id+".literal.premises",JSON.stringify(pos.map(norm))===JSON.stringify(c.positive.map(norm)));
  ck(c.id+".literal.target",norm(z.returnType)===norm(c.target));
  const count=z.groups.filter(g=>/: Nat\)$/.test(g)).flatMap(g=>g.slice(1,g.indexOf(":")).trim().split(/\s+/)).length;
  ck(c.id+".at.most.five.nats",count<=5);
  ck(c.id+".one.application",(bodies[map.public].match(new RegExp("\\b"+c.id+"\\b","g"))??[]).length===1);
  const ty=z.returnType.replace(/\b[A-Za-z_][A-Za-z0-9_]*\b/g,t=>map.args[t]??t);
  if(map.row)env[map.row]=ty;else ck("lower.scalar.output",norm(ty)===norm(U.signature(s,map.public).returnType));
 }
 for(const p of m.publics){
  for(const mt of bodies[p.name].matchAll(/\b(hCol|h[KJCBFAE]Col|kRow|jRow|cRow|bRow|fRow|aRow|eRow)((?:\.[12])+)\b/g)){
   const ty=T.at(env[mt[1]],mt[2].slice(1).split(".").map(Number));
   ck("projection."+projections.length,typeof ty==="string"&&ty.length>0);projections.push({public:p.name,term:mt[0],type:ty});
  }
 }
 ck("ng.final.f18",norm(T.at(env.bRow,[2,2]))===norm(U.signature(s,m.publics[1].name).returnType));
 ck("ng.final.exact",bodies[m.publics[1].name].includes("exact bRow.2.2"));
 const final=/exact ⟨([\s\S]*?)⟩\s*$/.exec(bodies[m.publics[2].name]);ck("grow.final.exists",!!final);
 const args=final[1].split(",").map(x=>x.trim()),targets=T.split(T.strip(U.signature(s,m.publics[2].name).returnType),"∧");
 ck("grow.nine.outputs",args.length===9&&targets.length===9);
 for(let i=0;i<args.length;i++){const[v,...path]=args[i].split("."),ty=T.at(env[v],path.map(Number));ck("grow.output."+i,norm(ty)===norm(targets[i]));}
 const checksNeeded=[
 [0,"q (i-1)=3+9*h ∧ carry q i=h ∧ backCarry q L (i-1)=h"],
 [0,"(hRoom : 0<i ∧ i<L)"],
 [1,"carry k i=0 ∧ carry j i=1 ∧ carry c i=1 ∧ carry b i=0"],
 [1,"backCarry k N i=0 ∧ backCarry j N i=0 ∧ backCarry c N i=0 ∧ backCarry b N i=0"],
 [2,"f (i-1)=3 ∧ a (i-1)=4 ∧ e (i-1)=12"],
 [2,"carry f i=0 ∧ carry a i=0 ∧ carry e i=1"],
 [2,"backCarry f N (i-1)=0 ∧ backCarry a (N+1) (i-1)=0 ∧ backCarry e (N+2) (i-1)=1"]];
 for(let i=0;i<checksNeeded.length;i++){const[j,t]=checksNeeded[i];ck("literal.interface."+i,m.publics[j].header.includes(t));}
 ck("audit.correction.retained",input.auditCorrection.before.git_blob==="e9682b9de1b2f0cc077d58d7003ffac652066813"&&input.auditCorrection.after.git_blob===m.audit.git_blob&&m.audit_corrections===1);
 ck("two.equal.builds",input.buildCheck.status==="PASS_TWO_EQUAL_BUILDS");
 ck("linear.exact.status",input.linear.status==="PASS_EXACT_INTEGER_IMPLICATION_CHECKS_NOT_NATIVE"&&input.linear.checks===118&&input.linear.implications===8&&input.linear.negated_clauses===108);
 return{schema:"p196-seven-three-forward-author-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks,check_count:checks.length,projections,public_arities:[10,23,21],source:m.source,audit:m.audit,source_corrections:0,audit_corrections:1,scalar_count:8,maximum_scalar_nats:5,linear:input.linear,native_calls:0,global_claim:false};
}
