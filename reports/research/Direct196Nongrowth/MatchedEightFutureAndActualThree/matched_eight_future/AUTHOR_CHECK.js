function checkMatchedEightFuture(input){
 const {H,U,T}=new Function(input.engine+input.parser+"return{H,U,T};")();
 const checks=[],ck=(id,ok)=>{if(!ok)throw Error(id);checks.push({id,status:"PASS"});};
 const norm=s=>(T.strip(s).match(/[A-Za-z_][A-Za-z0-9_']*|\d+|[^\s]/g)||[]).join(" ");
 const s=input.source,a=input.audit,m=input.metadata;
 ck("source.pin",H.textPin(s).git_blob===m.source.git_blob);
 ck("audit.pin",H.textPin(a).git_blob===m.audit.git_blob);
 ck("selected.current32",H.textPin(input.current32).git_blob==="292f578b3b64a7a825f45ca85ba78b4a588f4b6e");
 ck("literal.imports",JSON.stringify(s.match(/^import .+$/gm))===JSON.stringify(input.imports.map(x=>"import "+x)));
 const clean=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("no.unchecked.proof",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(clean));
 for(const n of input.reusedNames)ck("literal.D12."+n,U.decl(s,n).trim()===U.decl(input.d12,n).trim());
 for(const n of ["back_bit","growing_balance","nongrowing_balance","column_constraints"])ck("literal.physical."+n,U.decl(s,n).trim()===U.decl(input.helperParent,n).trim());
 const bodies={};
 for(const p of m.publics){
  const z=U.signature(s,p.name);bodies[p.name]=U.decl(s,p.name);
  ck(p.name+".arity",z.names.length===p.arity&&new Set(z.names).size===p.arity);
  ck(p.name+".header",z.header===p.header);
  ck(p.name+".audit",a.includes(z.header.replace("theorem "+p.name,"theorem audit_"+p.name).trim()+" := by\n  exact "+m.module+"."+p.name+" "+z.names.join(" ")));
  ck(p.name+".print.axioms",a.includes("#print axioms "+m.module+"."+p.name));
 }
 ck("exact.arities",JSON.stringify(m.publics.map(x=>x.arity))==="[20,21,47]");
 ck("no.caller.contradiction",m.publics.every(p=>!U.signature(s,p.name).binderText.includes("False")));
 ck("core.false",U.signature(s,m.publics[0].name).returnType==="False");
 ck("aggregate.false",U.signature(s,m.publics[2].name).returnType==="False");
 ck("core.only.index.omega",(bodies[m.publics[0].name].match(/\bomega\b/g)||[]).length===1&&bodies[m.publics[0].name].includes("have hi0 : 0<i+1 := by omega"));
 ck("guard.no.omega",!/\bomega\b/.test(bodies[m.publics[1].name]));
 ck("aggregate.no.omega",!/\bomega\b/.test(bodies[m.publics[2].name]));
 const n="eighteen_nongrowing_ports",z=U.signature(s,n),c=input.linearInput.cases[0];
 const natGroups=z.groups.filter(g=>norm(g.slice(g.indexOf(":")+1,-1))==="Nat");
 ck("one.new.scalar",input.linearInput.cases.length===1&&c.id===n);
 ck("four.new.scalar.nats",natGroups.flatMap(g=>g.slice(1,g.indexOf(":")).trim().split(/\s+/)).length===4);
 const premises=z.groups.filter(g=>norm(g.slice(g.indexOf(":")+1,-1))!=="Nat").map(g=>g.slice(g.indexOf(":")+1,-1).trim());
 ck("new.scalar.literal.premises",JSON.stringify(premises.map(norm))===JSON.stringify(c.positive.map(norm)));
 ck("new.scalar.literal.conclusion",norm(z.returnType)===norm(c.target));
 ck("scalar.report.bound",input.linear.check_count===42&&input.linear.negated_clauses===40&&input.linear.implications===1);
 const callRecords=[];
 for(const c of input.calls){
  const body=bodies[c.public],at=body.indexOf(c.text);
  ck(c.id+".exact.call",at>=0&&body.indexOf(c.text,at+1)<0);
  const parent=c.dependency==="self"?s:input[c.dependency],sig=U.signature(parent,c.theorem);
  ck(c.id+".full.arity",sig.names.length===c.arity);
  ck(c.id+".argument.count",c.arguments.length===c.arity);
  ck(c.id+".argument.tokens",norm(c.text.slice(c.text.indexOf(c.theorem)+c.theorem.length))===norm(c.arguments.join(" ")));
  callRecords.push({id:c.id,theorem:c.theorem,full_arity:c.arity,arguments:c.arguments});
 }
 const current=U.signature(input.current32,"matched_eight_current_ports");
 ck("current32.full",current.names.length===32&&T.split(current.returnType,"∧").length===11);
 ck("current32.exact.required.outputs",norm(current.returnType)===norm("e i=3 ∧ d i=9 ∧ u i=9 ∧ r i=18 ∧ carry e (i+1)=0 ∧ backCarry e (N+2) i=0 ∧ carry d (i+1)=1 ∧ carry u (i+1)=0 ∧ backCarry d (N+3) (i+1)=0 ∧ backCarry u (N+3) (i+1)=0 ∧ backCarry r (N+3) i=1"));
 ck("guard.exact.five.outputs",norm(U.signature(s,m.publics[1].name).returnType)===norm("backCarry r L (i+1)=0 ∧ q i=17 ∧ s i=16 ∧ backCarry q L i=1 ∧ carry q (i+1)=1"));
 ck("guard.next.reflected.S",U.signature(s,m.publics[1].name).header.includes("(s i) (carry s i+backCarry s (L+1) (i+1)) z"));
 ck("aggregate.next.reflected.S",U.signature(s,m.publics[2].name).header.includes("(s i) (carry s i+backCarry s (N+4) (i+1)) z"));
 ck("no.next.S.guard",!U.signature(s,m.publics[2].name).binderText.includes("DoubleLowGuard (s (i+1))"));
 ck("current.room.reused",bodies[m.publics[2].name].includes("have hRoom := narrow_index_room i N hi"));
 ck("core.contradiction.exact",bodies[m.publics[0].name].includes("exact (by decide : ¬ (2≤(1 : Nat))) (Nat.le_trans hLarge hSmall)"));
 ck("selected.build.receipt",input.build.status==="PASS_TWO_SELECTED_COMPLETE_OUTPUTS_IDENTICAL");
 return{schema:"p196-matched-eight-future-author-source-review-v1",status:"PASS_SOURCE_INTERFACE_AND_NEW_SCALAR_CHECKS_NOT_NATIVE",checks,check_count:checks.length,public_arities:[20,21,47],calls:callRecords,new_scalar:input.linear,source:m.source,audit:m.audit,coverage:"Exact interfaces, literal reused declarations, full named applications, two output equalities and one new scalar implication. Independent detailed proof-type review and native Lean remain required.",source_corrections:0,audit_corrections:0,native_calls:0,global_claim:false};
}
return checkMatchedEightFuture(input);
