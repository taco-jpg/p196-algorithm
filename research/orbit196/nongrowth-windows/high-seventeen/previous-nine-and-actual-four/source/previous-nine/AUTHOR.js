function checkPreviousNineInlet(input){
 const {H,U,T}=new Function(input.engine+input.parser+"return{H,U,T};")();
 const checks=[];const ck=(id,ok,detail={})=>{if(!ok)throw Error(id+" "+JSON.stringify(detail));checks.push({id,pass:true,...detail});};
 const norm=s=>(T.strip(s).match(/[A-Za-z_][A-Za-z0-9_']*|\d+|[^\s]/g)||[]).join(" ");
 const s=input.source,a=input.audit,m=input.metadata,p=m.publics[0],z=U.signature(s,p.name),body=U.decl(s,p.name);
 ck("source.pin",H.textPin(s).git_blob===m.source.git_blob);
 ck("audit.pin",H.textPin(a).git_blob===m.audit.git_blob);
 ck("accepted.ray.pin",H.textPin(input.ray).git_blob==="1e52b86fcf4ed3fa3b2e5081fe8d3433174dd903");
 ck("only.accepted.ray.import",JSON.stringify(s.match(/^import .+$/gm))===JSON.stringify(["import P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay"]));
 const clean=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("no.holes.or.extra.axioms",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(clean));
 for(const n of ["back_bit","growing_balance","column_constraints"])ck("literal.helper."+n,U.decl(s,n).trim()===U.decl(input.helperParent,n).trim());
 ck("one.public",(s.match(/^theorem /gm)||[]).length===1);
 ck("full14",z.names.length===14&&new Set(z.names).size===14);
 ck("header.literal",z.header===p.header);
 ck("full.imported.audit",a.includes(z.header.replace("theorem "+p.name,"theorem audited_"+p.name)+" := by\n  exact "+m.namespace+"."+p.name+" "+z.names.join(" ")));
 ck("audit.axioms.query",(a.match(/#print axioms /g)||[]).length===1&&a.includes("#print axioms "+m.namespace+"."+p.name));
 ck("source.no.query",!s.includes("#print"));
 ck("public.no.omega",!/\bomega\b/.test(body));
 ck("no.caller.False",!z.binderText.includes("False"));
 ck("no.guard.premise",!/Guard|guard/.test(z.binderText));
 ck("exact.SAME.map",norm(z.binderText).includes(norm("(hMap : ∀ j, j<N → nextColumns q N j=s j)")));
 ck("exact.conclusion",norm(z.returnType)===norm("q i≠9"));
 ck("actual.index.room",norm(z.binderText).includes(norm("(hi0 : 0<i) (hi : i<N)")));
 ck("previous.index.cancellation",body.includes("Nat.sub_add_cancel (Nat.succ_le_of_lt hi0)"));
 const scalar=U.signature(s,"narrow_previous_nine_one_back_ports"),groups=scalar.groups.map(g=>({names:g.slice(1,g.indexOf(":")).trim().split(/\s+/),type:g.slice(g.indexOf(":")+1,-1).trim()})),c=input.linearInput.cases[0];
 ck("new.scalar.only3Nat",groups.filter(g=>g.type==="Nat").flatMap(g=>g.names).length===3);
 ck("new.scalar.exact.premises",JSON.stringify(groups.filter(g=>g.type!=="Nat").map(g=>norm(g.type)))===JSON.stringify(c.positive.map(norm)));
 ck("new.scalar.exact.conclusion",norm(scalar.returnType)===norm(c.target));
 ck("new.scalar.certificate",input.linear.implications===1&&input.linear.counterexample_clauses===8&&input.linear.checks.length===9&&input.linear.native===0);
 ck("one.new.scalar.execution",input.linearExecutions===1);
 const callRecords=[];
 for(let j=0;j<input.calls.length;j++){const c=input.calls[j],sig=U.signature(c.dependency==="ray"?input.ray:s,c.theorem);ck("call"+j+".arity",sig.names.length===c.args.length);ck("call"+j+".full.literal",norm(body).includes(norm((c.qualifier||"")+c.theorem+" "+c.args.join(" "))));callRecords.push({theorem:c.theorem,args:c.args,arity:sig.names.length});}
 const contracts={hCol:U.signature(s,"column_constraints").returnType,hPreviousCol:U.signature(s,"column_constraints").returnType,hPorts:scalar.returnType};
 const projections=[...body.matchAll(/\b(hCol|hPreviousCol|hPorts)((?:\.[12])+)/g)].map(x=>({name:x[1],path:x[2].split(".").slice(1).map(Number)}));
 for(let j=0;j<projections.length;j++){const p=projections[j];p.contract=T.at(contracts[p.name],p.path);ck("projection"+j+".exact.leaf",T.split(p.contract,"∧").length===1);}
 ck("single.accepted.ray.application",(body.match(/GrowingMatchedNineFiniteRay\.growing_matched_nine_ray_impossible/g)||[]).length===1);
 ck("one.construction",input.constructionExecutions===1);
 return{schema:"p196-previous-nine-one-back-author-source-review-v1",status:"PASS_SOURCE_INTERFACES_AND_NEW_INTEGER_IMPLICATION_NOT_NATIVE",check_count:checks.length,checks,source:m.source,audit:m.audit,public_arity:14,calls:callRecords,call_count:callRecords.length,argument_count:callRecords.reduce((n,c)=>n+c.arity,0),projection_count:projections.length,projections,new_integer:{implications:1,checks:9,negated_clauses:8},source_corrections:0,audit_corrections:0,native:0,independent:"PENDING388",global_claim:false};
}
