function checkSevenFourCorridor(input){
 const {H,U,T}=new Function(input.engine+input.parser+"return{H,U,T};")(),checks=[],projections=[],norm=s=>T.compact(T.strip(s)),ck=(id,b)=>{if(!b)throw Error(id);checks.push({id,status:"PASS"});};
 const s=input.source,a=input.audit,m=input.metadata;
 ck("source.pin",H.textPin(s).git_blob===m.source.git_blob);ck("audit.pin",H.textPin(a).git_blob===m.audit.git_blob);
 ck("accepted69_only_import",JSON.stringify(s.match(/^import .+$/gm))===JSON.stringify(["import P196.Direct196Nongrowth.OlderHighAdjacentBounds"]));
 const clean=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");ck("no_holes_or_unchecked_axioms",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(clean));
 for(const n of ["back_bit","growing_balance","nongrowing_balance","column_constraints"])ck("literal_helper."+n,U.decl(s,n)===U.decl(input.helperParent,n));
 const col=U.signature(s,"column_constraints").returnType;
 for(const c of input.linearInput.cases){
  const sig=U.signature(s,c.id),pos=sig.groups.map(g=>g.slice(g.indexOf(":")+1,-1).trim()).filter(t=>t!=="Nat");
  ck(c.id+".exact_premises",JSON.stringify(pos.map(norm))===JSON.stringify(c.positive.map(norm)));
  ck(c.id+".exact_target",norm(sig.returnType)===norm(c.target));
  const n=sig.groups.filter(g=>/: Nat\)$/.test(g)).flatMap(g=>g.slice(1,g.indexOf(":")).trim().split(/\s+/)).length;ck(c.id+".at_most5_nats",n<=5);
 }
 for(let k=0;k<m.publics.length;k++){
  const p=m.publics[k],q=U.signature(s,p.name),body=U.decl(s,p.name),cfg=input.configs[k],env={};
  ck(p.name+".full_arity",q.names.length===[15,21][k]);ck(p.name+".unique_binders",new Set(q.names).size===q.names.length);
  ck(p.name+".header",q.header===p.header);ck(p.name+".literal_audit",a.includes(q.header.replace("theorem "+p.name,"example")));
  ck(p.name+".full_audit_application",a.includes("exact "+m.module+"."+p.name+" "+q.names.join(" ")));
  ck(p.name+".axiom_print",a.includes("#print axioms "+m.module+"."+p.name));ck(p.name+".no_broad_public_omega",!body.includes("omega"));
  ck(p.name+".no_false_or_guard_assumption",!/False|Palindrome|Guard/.test(q.binderText));
  for(const v of cfg.interface)ck(p.name+".interface."+v,q.header.includes(v));
  for(const [v,map]of Object.entries(cfg.columns))env[v]=col.replace(/\bq\b/g,map.q).replace(/\bL\b/g,map.width);
  for(const [v,entry]of Object.entries(cfg.rows)){
   const z=U.signature(s,entry.scalar);
   env[v]=z.returnType.replace(/\b[A-Za-z_][A-Za-z0-9_]*\b/g,t=>entry.args[t]??t);
   ck(p.name+".single_scalar."+v,(body.match(new RegExp("\\b"+entry.scalar+"\\b","g"))??[]).length===1);
  }
  for(const mt of body.matchAll(/\b([A-Za-z][A-Za-z0-9_]*)((?:\.[12])+)\b/g)){
   if(!env[mt[1]])continue;const type=T.at(env[mt[1]],mt[2].slice(1).split(".").map(Number));
   ck("projection."+projections.length,typeof type==="string"&&type.length>0);projections.push({endpoint:p.name,term:mt[0],type});
  }
  const f=/exact ⟨([\s\S]*?)⟩\s*$/.exec(body);ck(p.name+".final_exists",!!f);
  const args=f[1].split(",").map(x=>x.trim()),targets=T.split(T.strip(q.returnType),"∧");ck(p.name+".final_count",args.length===cfg.finalCount&&targets.length===cfg.finalCount);
  args.forEach((arg,i)=>{const[v,...path]=arg.split("."),type=path.length?T.at(env[v],path.map(Number)):env[v];ck(p.name+".final_field."+i,norm(type)===norm(targets[i]));});
 }
 const g=U.decl(s,m.publics[1].name),parent=U.signature(input.acceptedParent,"growing_next_bound_of_matched_previous");
 ck("accepted69.full10",parent.names.length===10);ck("accepted69.exact_pin",H.textPin(input.acceptedParent).git_blob===m.accepted_parent.source);
 ck("accepted69.direct_call",g.includes("P196.Direct196Nongrowth.OlderHighAdjacentBounds.growing_next_bound_of_matched_previous\n      f a N (i-1) 1 hf hFG"));
 ck("accepted69.same_map_room",g.includes("(by simpa only [hPrev] using hFA)\n      (by simpa only [hPrev] using hi) hMatched"));
 ck("accepted69.previous_index",g.includes("have hPrev : i-1+1=i := Nat.sub_add_cancel (Nat.succ_le_of_lt hi0)"));
 ck("accepted69.match_derived",g.includes("simpa only [hFP,hFB,Nat.mul_zero,Nat.add_zero] using (Nat.le_refl 1)"));
 ck("linear.PASS",input.linear.status==="PASS_EXACT_INTEGER_IMPLICATION_CHECKS_NOT_NATIVE"&&input.linear.checks===517&&input.linear.implications===7&&input.linear.clauses===502);
 return{schema:"p196-seven-four-corridor36-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",check_count:checks.length,checks,projections,source:m.source,audit:m.audit,public_arities:[15,21],linear:input.linear,linear_report:input.linearReportPin,accepted_parent:m.accepted_parent,source_corrections:0,native_calls:0,global_claim:false};
}