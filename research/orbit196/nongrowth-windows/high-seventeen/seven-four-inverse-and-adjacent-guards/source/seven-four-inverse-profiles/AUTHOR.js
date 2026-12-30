function checkSevenFourInverse(input){
 const {H,U,T}=new Function(input.engine+input.parser+"return{H,U,T};")(),checks=[],projections=[],norm=t=>T.compact(T.strip(t));
 const ck=(id,b)=>{if(!b)throw Error(id);checks.push({id,status:"PASS"});},s=input.source,a=input.audit,m=input.metadata;
 ck("source.pin",H.textPin(s).git_blob===m.source.git_blob);ck("audit.pin",H.textPin(a).git_blob===m.audit.git_blob);
 ck("import.Foundation_only",JSON.stringify(s.match(/^import .+$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]));
 const clean=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("no_holes_unsafe_custom_axioms",!/\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(clean));
 for(const n of input.helperNames)ck("literal_helper."+n,U.decl(s,n)===U.decl(input.helperParent,n));
 const col=U.signature(s,"column_constraints").returnType;
 for(let k=0;k<m.publics.length;k++){const p=m.publics[k],sig=U.signature(s,p.name),body=U.decl(s,p.name);
  ck(p.name+".arity",sig.names.length===[21,23,13][k]);ck(p.name+".unique_binders",new Set(sig.names).size===sig.names.length);
  ck(p.name+".header",sig.header===p.header);ck(p.name+".audit_literal",a.includes(sig.header.replace("theorem "+p.name,"example")));
  ck(p.name+".complete_audit_application",a.includes("exact "+m.module+"."+p.name+" "+sig.names.join(" ")));
  ck(p.name+".axiom_print",a.includes("#print axioms "+m.module+"."+p.name));
  ck(p.name+".strict_room",sig.header.includes("(hi : i<N)"));
  ck(p.name+".no_assumed_false",sig.groups.every(g=>!/\bFalse\b/.test(g)));
  for(const mt of body.matchAll(/\b(h(?:[FAEKCBM]C|JCol))((?:\.[12])+)\b/g)){const path=mt[2].slice(1).split(".").map(Number),type=T.at(col,path);ck("column_projection."+projections.length,typeof type==="string"&&type.length>0);projections.push({endpoint:p.name,projection:mt[0],generic_type:type});}
 }
 const g=U.decl(s,m.publics[0].name),o=U.decl(s,m.publics[1].name),p=U.decl(s,m.publics[2].name);
 for(const t of ["f (i-1)=7 ∧ a (i-1)=8 ∧ e (i-1)=11","carry f i=0 ∧ carry a i=0 ∧ carry e i=1","(hD : d i=9)","backCarry f N (i+1)=1","(ha : Admissible (N+1) a) (he : Admissible (N+2) e)"])ck("growth.interface."+t,g.includes(t));
 for(const t of ["carry k i=0 ∧ carry j i=1 ∧ carry c i=1 ∧ carry b i=1","(hF : f i=1 ∨ f i=9 ∨ f i=10)","have hJCol := column_constraints j N i hj hi","rw [hJC] at hJM","backCarry b N (i+1)=1"])ck("older.interface."+t,o.includes(t));
 ck("older.no_map_shadow",!o.includes("have hJC :="));ck("growth.no_public_omega",!g.includes("omega"));ck("older.no_public_omega",!o.includes("omega"));
 for(const t of ["(hMPrev : m (i-1)=18)","(hMLow : carry m i=1)","(hMBackPrev : backCarry m N (i-1)=1)","(hK : k i=13)","m i=4 ∧ carry m (i+1)=0 ∧ backCarry m N i=0","m i=13 ∧ carry m (i+1)=1 ∧ backCarry m N i=1"])ck("matched.interface."+t,p.includes(t));
 const scalars=new Map(input.scalarNames.map(n=>{const q=U.signature(s,n);return[n,{sig:q,premises:q.groups.map(g=>g.slice(g.indexOf(":")+1,-1).trim()).filter(x=>x!=="Nat")}];}));
 ck("new_scalars.twelve",scalars.size===12);const cuts=new Map(m.carry_cuts),seenCuts=new Set;
 for(const c of input.linearInput.cases){if(c.id.endsWith(".next_carry_bound")){const name=c.id.slice(0,-".next_carry_bound".length),l=scalars.get(name),v=cuts.get(name),known=new Set(l.premises.flatMap(t=>[t,...T.split(T.strip(t),"∧")]).map(norm));
   ck(c.id+".target",c.target===v+"≤1");ck(c.id+".source_intermediate",U.decl(s,name).includes("have hNextBit : "+v+"≤1 := by omega"));
   for(const x of c.positive)ck(c.id+".premise."+norm(x),known.has(norm(x)));seenCuts.add(name);
  }else{const l=scalars.get(c.id),v=cuts.get(c.id),expected=[...l.premises,...(v?[v+"≤1"]:[])];ck(c.id+".target",norm(c.target)===norm(l.sig.returnType));ck(c.id+".exact_premises",JSON.stringify(c.positive.map(norm))===JSON.stringify(expected.map(norm)));if(v)ck(c.id+".cut_already_checked",seenCuts.has(c.id));}
 }
 ck("linear.PASS",input.linear.status==="PASS_EXACT_INTEGER_IMPLICATION_CHECKS_NOT_NATIVE"&&input.linear.checks===14101&&input.linear.implications===21&&input.linear.clauses===14077);
 ck("linear.only12and9",input.linearInput.cases.length===21&&seenCuts.size===9);
 return{schema:"p196-seven-four-inverse57-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",check_count:checks.length,checks,projections,public_arities:[21,23,13],total_public_arguments:57,new_scalar_count:12,derived_carry_bounds:9,source:m.source,audit:m.audit,linear:input.linear,linear_report:input.linearReportPin,linear_parts:input.linearPartsPin,report_transfer_history:input.transferHistoryPin,source_corrections:0,native_calls:0,old_helper_reproof:0,actual196_attachment:false,global_claim:false};
}