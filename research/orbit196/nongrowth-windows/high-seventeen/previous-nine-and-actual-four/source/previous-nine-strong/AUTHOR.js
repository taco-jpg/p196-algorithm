function checkPreviousNineStrong(input){
 const {H,U,T}=new Function(input.engine+input.parser+"return{H,U,T};")();
 const checks=[];const ck=(id,ok,detail={})=>{if(!ok)throw Error(id+" "+JSON.stringify(detail));checks.push({id,pass:true,...detail});};
 const norm=s=>(T.strip(s).match(/[A-Za-z_][A-Za-z0-9_']*|\d+|[^\s]/g)||[]).join(" ");
 const s=input.source,a=input.audit,m=input.metadata,inv=input.inverse,old=input.old;
 ck("source.pin",H.textPin(s).git_blob===m.source.git_blob);ck("audit.pin",H.textPin(a).git_blob===m.audit.git_blob);
 ck("old.source.literal.pin",H.textPin(old.source).git_blob==="f4239d4aff82adcf3be3fb82b23882bfc0cb70a3");
 ck("old.audit.literal.pin",H.textPin(old.audit).git_blob==="90e9268c0e74f98406184c67d55eef3c1e6b4487");
 ck("whole.source.inverse",s.slice(0,-inv.source_end.length-inv.source_append.length)+inv.source_end===old.source);
 ck("whole.audit.inverse",a.slice(0,-inv.audit_end.length-inv.audit_append.length)+inv.audit_end===old.audit);
 ck("source.exact.append",s.endsWith(inv.source_append+inv.source_end));
 ck("audit.exact.append",a.endsWith(inv.audit_append+inv.audit_end));
 ck("old.peer.reused",input.oldPeer.checks===175&&input.oldPeer.findings===14);
 ck("old.producers.not.executed",input.oldProducerExecutions===0);
 const first=U.signature(s,m.publics[0].name),newPub=U.signature(s,m.publics[1].name),body=U.decl(s,m.publics[1].name);
 ck("first.public.header.literal",first.header===U.signature(old.source,m.publics[0].name).header);
 ck("second.identical.binder.groups",JSON.stringify(first.groups.map(norm))===JSON.stringify(newPub.groups.map(norm)));
 ck("second.full14",newPub.names.length===14);
 ck("complete28",first.names.length+newPub.names.length===28);
 ck("new.False",newPub.returnType==="False");
 ck("no.caller.False",!newPub.binderText.includes("False"));
 ck("no.new.guard",!/Guard|guard/.test(newPub.binderText));
 ck("new.full.audit",a.includes(newPub.header.replace("theorem "+m.publics[1].name,"theorem audited_"+m.publics[1].name)+" := by\n  exact "+m.namespace+"."+m.publics[1].name+" "+newPub.names.join(" ")));
 ck("two.complete.axiom.queries",(a.match(/#print axioms /g)||[]).length===2);
 ck("no.source.queries",!s.includes("#print"));
 ck("no.public.omega",!/\bomega\b/.test(body));
 const clean=inv.source_append.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("no.added.holes",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(clean));
 const scalar=U.signature(s,"narrow_previous_nine_one_back_force_nine"),gs=scalar.groups.map(g=>({names:g.slice(1,g.indexOf(":")).trim().split(/\s+/),type:g.slice(g.indexOf(":")+1,-1).trim()})),prem=gs.filter(g=>g.type!=="Nat").map(g=>g.type);
 ck("five.new.Nat.variables",gs.filter(g=>g.type==="Nat").flatMap(g=>g.names).length===5);
 ck("exact.original.seven.premises",prem.length===7&&JSON.stringify(prem.map(norm))===JSON.stringify(input.linearInput.composition.original_premises.map(norm)));
 ck("exact.original.target",norm(scalar.returnType)===norm(input.linearInput.composition.original_target));
 const c0=input.linearInput.cases[0],c1=input.linearInput.cases[1];
 ck("intermediate.only.derived",norm(c0.target)==="n = 0"&&JSON.stringify(c0.positive.map(norm))===JSON.stringify(prem.map(norm)));
 ck("second.composes.intermediate",JSON.stringify(c1.positive.map(norm))===JSON.stringify([...prem,c0.target].map(norm))&&norm(c1.target)===norm(scalar.returnType));
 ck("two.new.integer.certificates",input.linear.implications===2&&input.linear.counterexample_clauses===16&&input.linear.checks.length===20&&input.linear.native===0);
 ck("failed.initial.search.preserved",input.failedLinear.status==="CERTIFICATE_SEARCH_FAILED_NO_MATHEMATICAL_COUNTEREXAMPLE_ESTABLISHED"&&input.linearExecutions===2);
 const callRecords=[];
 for(let j=0;j<input.calls.length;j++){const c=input.calls[j],sig=U.signature(s,c.theorem);ck("call"+j+".arity",sig.names.length===c.args.length);ck("call"+j+".literal",norm(body).includes(norm(c.theorem+" "+c.args.join(" "))));callRecords.push({...c,arity:sig.names.length});}
 const con=U.signature(s,"column_constraints").returnType;
 const projections=[...body.matchAll(/\b(hQCol|hPreviousCol|hSCol)((?:\.[12])+)/g)].map(x=>({name:x[1],path:x[2].split(".").slice(1).map(Number)}));
 for(let j=0;j<projections.length;j++){projections[j].contract=T.at(con,projections[j].path);ck("projection"+j+".leaf",T.split(projections[j].contract,"∧").length===1);}
 ck("S.room.derived",body.includes("Nat.lt_trans hi (Nat.lt_succ_self N)"));
 ck("no.following.room.added",!newPub.binderText.includes("i+1"));
 ck("final.contradiction",body.includes("exact hNotNine hNine"));
 ck("one.additive.construction",input.constructionExecutions===1);
 return{schema:"p196-previous-nine-strong-author-source-review-v1",status:"PASS_INCREMENTAL_SOURCE_AND_COMPOSED_INTEGER_CERTIFICATES_NOT_NATIVE",checks,check_count:checks.length,calls:callRecords,call_count:callRecords.length,argument_count:callRecords.reduce((n,c)=>n+c.arity,0),projections,projection_count:projections.length,source:m.source,audit:m.audit,public_arities:[14,14],old_peer_reused:[175,14],new_scalar_contracts:1,new_integer_implications:2,new_integer_checks:20,new_negated_clauses:16,failed_initial_certificate_search_preserved:true,source_corrections:0,audit_corrections:0,native:0,independent:"ACTIVE388",global_claim:false};
}