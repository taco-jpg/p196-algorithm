function checkSixSevenFour(input){
 const {H,U,T}=new Function(input.engine+input.parser+"return{H,U,T};")(),checks=[],projections=[];
 const ck=(id,pass)=>{if(!pass)throw Error(id);checks.push({id,status:"PASS"});},norm=t=>T.compact(T.strip(t));
 const s=input.source,a=input.audit,m=input.metadata,expected=[16,16,19];
 ck("source.pin",H.textPin(s).git_blob===m.source.git_blob);
 ck("audit.pin",H.textPin(a).git_blob===m.audit.git_blob);
 ck("import.exact_foundation",JSON.stringify(s.match(/^import .+$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]));
 ck("namespace.exact",s.includes("namespace "+m.module)&&s.includes("end "+m.module));
 const clean=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("no_holes_unsafe_custom_axioms",!/\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(clean));
 ck("private.repair.inverse",s.replace("    apply Classical.byContradiction\n    intro h\n","    by_contra h\n")===input.oldSource);
 for(const n of input.helperNames)ck("private.literal."+n,U.decl(s,n)===U.decl(input.helperParent,n));
 const col=U.signature(s,"column_constraints").returnType;
 for(let k=0;k<m.publics.length;k++){
  const p=m.publics[k],sig=U.signature(s,p.name),body=U.decl(s,p.name);
  ck(p.name+".arity",sig.names.length===expected[k]);ck(p.name+".literal_header",sig.header===p.header);
  ck(p.name+".arguments",JSON.stringify(sig.names)===JSON.stringify(p.arguments));
  ck(p.name+".literal_audit",a.includes(sig.header.replace("theorem "+p.name,"example")));
  ck(p.name+".full_audit_call",a.includes("exact "+m.module+"."+p.name+" "+sig.names.join(" ")));
  ck(p.name+".axiom_audit",a.includes("#print axioms "+m.module+"."+p.name));
  ck(p.name+".no_assumed_false",sig.groups.every(g=>!/\bFalse\b/.test(g)));
  ck(p.name+".strict_room",sig.header.includes("(hi : i<N)"));
  for(const mt of body.matchAll(/\b(h[AEUDR]C)((?:\.[12])+)\b/g)){
   const path=mt[2].slice(1).split(".").map(Number),type=T.at(col,path);
   ck(p.name+".projection"+projections.length,typeof type==="string"&&type.length>0);
   projections.push({endpoint:p.name,projection:mt[0],generic_type:type});
  }
 }
 const b=U.decl(s,m.publics[0].name),z=U.decl(s,m.publics[1].name),o=U.decl(s,m.publics[2].name);
 for(const term of ["(ha : Admissible N a) (he : Admissible (N+1) e)","(hi0 : 0<i)","(hLow : carry a i=0 ∧ carry e i=1)","(a (i-1)=7 ∧ e (i-1)=10)","(a (i-1)=8 ∧ e (i-1)=11)","growing_balance a N i ha hi0 hi hAG","growing_balance e (N+1) i he hi0 hEi hEG"])ck("bounds.retained."+term,b.includes(term));
 for(const term of ["(hBound : d i≤9)","carry d i=0 ∧ carry u i=0","backCarry d N i=1 ∧ backCarry u N i=0 ∧ backCarry r N i=0","narrow_one_zero_nine","narrow_nine_r","hRC.2.2.2.2.2.2.2.2"])ck("zero.retained."+term,z.includes(term));
 for(const term of ["(hBound : d i≤11)","carry d i=0 ∧ carry u i=0 ∧ carry r i=1","backCarry d N i=1 ∧ backCarry u N i=0 ∧ backCarry r N i=1","narrow_one_zero_one","narrow_r_eighteen_q","q i=17 ∧ backCarry r N (i+1)=0","q i=18 ∧ backCarry r N (i+1)=1"])ck("one.retained."+term,o.includes(term));
 const lemmas=new Map(input.scalarNames.map(n=>{const t=U.signature(s,n);return[n,{type:t.returnType,premises:t.groups.map(g=>g.slice(g.indexOf(":")+1,-1).trim()).filter(x=>x!=="Nat")}];}));
 const cases=input.linearInput.cases;
 ck("linear.completed",input.linear.status==="PASS_EXACT_INTEGER_IMPLICATION_CHECKS_NOT_NATIVE"&&input.linear.implications===9&&input.linear.clauses===225&&input.linear.checks===240);
 ck("linear.case_count",cases.length===9);
 const base=lemmas.get("narrow_one_zero_one"),known=new Set(base.premises.flatMap(t=>[t,...T.split(T.strip(t),"∧")]).map(norm));
 for(const c of cases){
  if(lemmas.has(c.id)){const l=lemmas.get(c.id);ck("linear."+c.id+".target",norm(c.target)===norm(l.type));ck("linear."+c.id+".premises",JSON.stringify(c.positive.map(norm))===JSON.stringify(l.premises.map(norm)));}
  else{for(const p of c.positive)ck("linear."+c.id+".derived_premise."+norm(p),known.has(norm(p)));known.add(norm(c.target));if(c.id==="narrow_one_zero_one_after_small")ck("linear.complete_original_one_return",norm(c.target)===norm(base.type));}
 }
 ck("linear.small_is_actual_intermediate",U.decl(s,"narrow_one_zero_one").includes("have hSmall : d≤9 := by"));
 ck("linear.only_staged_cuts",cases.filter(c=>!lemmas.has(c.id)).map(c=>c.id).join(",")==="one_zero_one_dn_bound,one_zero_one_small,narrow_one_zero_one_after_small");
 return{schema:"p196-six-seven-four-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",check_count:checks.length,checks,projections,public_arities:expected,total_public_arguments:51,source:m.source,audit:m.audit,universal_arithmetic:input.linear,linear_report:input.linearReportPin,source_readiness_corrections:1,source_history:input.sourceHistoryPin,old_private_helpers_literal:4,native_calls:0,actual196_attachment_verified:false,global_claim:false};
}