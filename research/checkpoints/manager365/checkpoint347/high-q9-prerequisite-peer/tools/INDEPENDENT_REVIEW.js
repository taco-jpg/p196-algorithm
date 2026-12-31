function independentReview(B,M){
 const H=Function(B[M.hashHelper])(),Z=JSON.parse(B[M.lexicalHelpers]);
 const E=Function(Z.E+";return {apiDecl,binderArgs};")(),R=Function(Z.R+";return {maskLeanPreservingLength};")(),P=Function(B[M.auditReader])();
 const checks=[],put=(id,pass)=>checks.push({id,pass:!!pass}),eq=(id,x,y)=>put(id,JSON.stringify(x)===JSON.stringify(y));
 const compact=s=>R.maskLeanPreservingLength(s).replace(/\s+/g,""),clean=s=>s.slice(0,R.maskLeanPreservingLength(s).trimEnd().length).trimEnd(),pin=x=>typeof x==="string"?x:x.git_blob;
 const unwrap=s=>{s=compact(s);while(s[0]==="("&&s.at(-1)===")"){let d=0,ok=true;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(!d&&i<s.length-1){ok=false;break;}}if(!ok)break;s=s.slice(1,-1);}return s;};
 const esc=s=>s.replace(/[.*+?^${}()|[\]\\]/g,"\\$&"),cache={},ident=p=>cache[p]||(cache[p]=H.ident(B[p]));
 const fields=["bytes","sha256","git_blob"];
 const counts=xs=>{const direct=xs.filter(x=>new RegExp("^exact @?"+esc(x.query)+"(?:\\s|$)").test(x.proof)).length;return[xs.length,xs.reduce((n,x)=>n+x.args.length,0),xs.length-direct,xs.filter(x=>/^(?:exact\s+)?(?:Iff\.rfl|rfl)$/.test(x.proof.trim())).length];};
 for(const x of M.inputs){put("input."+x.identity.git_blob+".body",typeof B[x.identity.git_blob]==="string");for(const f of fields)eq("input."+x.identity.git_blob+"."+f,ident(x.identity.git_blob)[f],x.identity[f]);}
 const suites={};
 for(const S of M.specs){
  const begin=checks.length,t=S.id,src=B[S.source],A=JSON.parse(B[S.api]),V=JSON.parse(B[S.inverse]),pub=P.blocks(B[S.public]),full=P.blocks(B[S.full]),prior=P.blocks(B[S.parentFull]);
  eq(t+".own_count",A.own_declarations.length,S.expected.own);eq(t+".used_count",A.supplied_and_used_contracts.length,S.expected.used);
  eq(t+".public_counts",counts(pub),S.expected.public);eq(t+".full_counts",counts(full),S.expected.full);
  for(const[key,p]of[["source",S.source],["public_audit",S.public],["full_audit",S.full]])for(const f of fields)eq(t+".selected."+key+"."+f,A.selected[key][f],ident(p)[f]);
  for(const[role,list]of[["own",A.own_declarations],["used",A.supplied_and_used_contracts]])for(const d of list){
   const owner=role==="own"?S.source:pin(d.owner),got=E.apiDecl(B[owner],d.name,owner);
   for(const f of["name","kind","qualified","header","binders","type","args","arity","body","declaration","offset"])eq(t+"."+role+"."+d.qualified+"."+f,got[f],d[f]);
   if(role==="used"){const x=full.find(x=>x.query===d.qualified);put(t+".audit."+d.qualified+".present",!!x);if(x){eq(t+".audit."+d.qualified+".binders",compact(x.binders),compact(d.binders));eq(t+".audit."+d.qualified+".args",x.args,d.args);if(d.kind==="def")eq(t+".audit."+d.qualified+".body",unwrap(x.type.slice(x.type.indexOf("↔")+1)),unwrap(clean(d.body)));else{eq(t+".audit."+d.qualified+".type",compact(x.type),compact(d.type));eq(t+".audit."+d.qualified+".application",compact(x.proof).replace(/^exact@/,"exact"),"exact"+d.qualified+d.args.join(""));}}}
  }

  for(const[i,name]of S.publicNames.entries()){
   const d=E.apiDecl(src,name,S.source),x=pub[i];
   eq(t+".public."+name+".query",x.query,d.qualified);eq(t+".public."+name+".binders",x.binders,d.binders);eq(t+".public."+name+".args",x.args,d.args);
   if(d.kind==="def"){eq(t+".public."+name+".body",unwrap(x.type.slice(x.type.indexOf("↔")+1)),unwrap(clean(d.body)));eq(t+".public."+name+".proof",x.proof,"exact Iff.rfl");}
   else{eq(t+".public."+name+".type",x.type,d.type);eq(t+".public."+name+".proof",x.proof,"exact "+d.qualified+" "+d.args.join(" "));}
   put(t+".public."+name+".namespace",x.opens.includes(S.namespace));put(t+".source."+name+".print",src.includes("#print axioms "+name));
   eq(t+".full_new."+name,full[prior.length+i].block,x.block);
  }
  eq(t+".full_delta",full.length-prior.length,pub.length);
  for(const[i,x]of prior.entries())eq(t+".literal_parent."+i+"."+x.query,full[i].block,x.block);
  put(t+".full_parent_bytes",B[S.full].includes(B[S.parentFull]));
  eq(t+".imports",(src.match(/^import\s+\S+/gm)||[]).map(x=>x.slice(7)),S.imports);
  for(const p of[S.public,S.full])put(t+".audit_import."+p,B[p].startsWith("import "+S.module+"\n"));
  for(const line of src.match(/^open .+$/gm)||[])for(const p of[S.public,S.full])put(t+".open."+p+"."+line,B[p].includes(line+"\n"));
  const th=E.apiDecl(src,S.theorem,S.source),parent=E.apiDecl(B[S.parentSource],S.parentTheorem,S.parentSource);
  eq(t+".original17.binders",th.binders,parent.binders);eq(t+".original17.args",th.args,parent.args);eq(t+".original17.count",th.arity,17);
  put(t+".whole_parent_first",compact(th.type).startsWith("("+compact(parent.type)+")∧"));
  eq(t+".parent_metadata",A.original17.parent_declaration.declaration,parent.declaration);
  put(t+".predicate_parent_first",compact(E.apiDecl(src,S.predicate,S.source).body).startsWith(S.parentPredicate));
  eq(t+".parent_once",(th.body.match(new RegExp("\\b"+S.parentTheorem+"\\b","g"))||[]).length,1);
  put(t+".retained_first",th.body.includes("refine ⟨retained, ?_⟩"));
  put(t+".same_k_j_count_walk",th.body.includes("retained.2 k positiveK before i highExit count positive bounded walk nine"));
  put(t+".no_new_return_contract",!/\b(?:FirstGReturn|PostReturn)\b/.test(R.maskLeanPreservingLength(th.type)));
  for(const bad of[/\bsorry\b/,/\badmit\b/,/\bby_contra\b/,/\bnative_decide\b/,/^axiom\s/m,/^import Mathlib/m])put(t+".excluded_token."+String(bad),!bad.test(R.maskLeanPreservingLength(src)));
  let forward=V.source.template,reverse=src;
  for(const c of V.source.copies){const d=E.apiDecl(B[pin(c.owner)],c.name,pin(c.owner)),own=E.apiDecl(src,c.name,S.source);
   eq(t+".copy."+c.name+".donor",clean(d.declaration),c.declaration);eq(t+".copy."+c.name+".target",clean(own.declaration),c.declaration);
   eq(t+".copy."+c.name+".placeholder_once",forward.split(c.placeholder).length-1,1);forward=forward.replace(c.placeholder,c.declaration);
   eq(t+".copy."+c.name+".span_once",reverse.split(c.declaration).length-1,1);reverse=reverse.replace(c.declaration,c.placeholder);}
  eq(t+".inverse.forward",forward,src);eq(t+".inverse.reverse",reverse,V.source.template);

  const role=t==="c356"?"C":"S",helper=B[M.aliases[role+"_INPUT:helper"]],pc=B[M.aliases[role+"_INPUT:parser_carrier"]],parser=pc.slice(0,pc.indexOf("\nfunction "))+"\n";
  const gen=Function("return "+B[S.generator])()({source:src,source_identity:ident(S.source),parent_full:B[S.parentFull],helper,parser});
  eq(t+".generated_public",gen.publicBody,B[S.public]);eq(t+".generated_full",gen.fullBody,B[S.full]);
  for(const f of fields)eq(t+".section."+f,H.ident(gen.section)[f],V.audits.own_section_identity[f]);
  const complete=JSON.parse(B[S.complete]),receipt=JSON.parse(B[S.receipt]);
  eq(t+".author_members",(complete.records||complete.members).length,18);
  for(const r of complete.records||complete.members){const id=H.ident(r.body);for(const f of fields)eq(t+".member."+r.path+"."+f,id[f],r.identity[f]);eq(t+".member."+r.path+".standalone",B[r.identity.git_blob],r.body);}
  for(const f of fields)eq(t+".receipt."+f,receipt.complete[f],ident(S.complete)[f]);
  const report=JSON.parse(B[S.authorReport]);eq(t+".author_report.total",report.total,S.authorChecks);eq(t+".author_report.passed",report.passed,S.authorChecks);eq(t+".author_report.failed",report.failed,0);put(t+".author_report.records",report.records.every(x=>x.pass===true));
  const special=full.filter(x=>!/^(?:exact\s+)?(?:Iff\.rfl|rfl)$/.test(x.proof.trim())&&!new RegExp("^exact @?"+esc(x.query)+"(?:\\s|$)").test(x.proof)).map(x=>x.query).sort();
  eq(t+".complete_body_extra_six",special,["DecimalDigits.carry","Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits","SevenColumnProjection.segment","OverflowCarryNormalization.iterPairs","Agent124.CodeCert.lookupC","Direct196Nongrowth.TwoEntryTenShiftedPhaseCore.IntervalSum"].sort());
  suites[t]={start:begin,end:checks.length,total:checks.length-begin,passed:checks.slice(begin).filter(x=>x.pass).length};
 }
 const C=M.specs[0],S=M.specs[1],D=(spec,name)=>E.apiDecl(B[spec.source],name,spec.source);
 const cb=D(C,"actual_zero_reflected_count").body,fb=D(C,"actual_zero_reflected_f").body,sb=D(S,"actual_zero_reflected_entry_impossible").body,ib=D(S,"actual_zero_reflected_middle_impossible").body;
 for(const[id,body,first,last]of[
 ["c356.count_room",cb,"have many","have previousStep := walk (count - 2)"],
 ["c356.same_middle_index",cb,"have middleIndex","have uMiddle"],
 ["c356.first_F_positive",fb,"have positiveF","have actual := actual_a_window"],
 ["c356.second_F_positive",cb,"have earlierFPositive","have emitted := actual_growing_eq"],
 ["518ab.count1_before_walk0",sb,"obtain ⟨profile, countOne⟩","have baseStep := walk 0"],
 ["518ab.Q_room_before_map",sb,"have room","have qPrevious"],
 ["518ab.UV_room_before_map",sb,"have room","have uCell"],
 ["518ab.Q_modes_before_inverse",sb,"have qModes","have inverse :="],
 ["518ab.actualUV_before_inverse",sb,"have actualUV : TrueUVAt","have inverse :="],
 ["518ab.U17_before_consumer",sb,"have uMiddle","exact actual_zero_reflected_middle_impossible"]])
 put(id,body.indexOf(first)>=0&&body.indexOf(last)>body.indexOf(first));
 for(const[id,body,span]of[
 ["c356.index",cb,"i + 2 * (count - 2) + 1 = s - 3"],
 ["c356.F_prior_floor",cb,"10 * carry f (J - (s - 4 - 1)) ≤ f (s - 4 - 1) + 1"],
 ["c356.E_upper",cb,"e (s - 4) = 5 + carry a (s - 3)"],
 ["c356.E_lower",cb,"have eLower : 8 ≤ e (s - 4)"],
 ["518ab.original_start",sb,"i + 2 * 0 = s - 2"],
 ["518ab.actual_growing_q",sb,"actual_growing_eq W q (s - 2) aq endQ"],
 ["518ab.inverse_guard",sb,"true_uv_eight_seventeen_inverse W u v q (s - 3) actualUV qModes"],
 ["518ab.actual_cut_rewrites",sb,"rw [nextIndex, uOrdinary, vOrdinary, uEarlyBack, vEarlyBack] at inverse"],
 ["518ab.true_U_bound",sb,"have uCap := au.2.2.1 (s - 3)"],
 ["518ab.supplied_U17",sb,"old dominance one zero rho bLow bBack cLow cBack muZero profile uMiddle"],
 ["518ab.same_F_lower",ib,"have eLower : 8 ≤ e (s - 4)"]])put(id,body.includes(span));

 const X=JSON.parse(B[S.inverse]).extracted_consumer;
 eq("518ab.extraction.original",clean(D(C,X.name).declaration),X.original);eq("518ab.extraction.selected",clean(D(S,"actual_zero_reflected_middle_impossible").declaration),X.selected);
 for(const k of["facts","suffix","inserted_index"])put("518ab.extraction.literal_"+k,X.original.includes(X[k]));
 const dedent=s=>s.split("\n").map(l=>l.startsWith(" ".repeat(X.dedent_spaces))?l.slice(X.dedent_spaces):l).join("\n");
 eq("518ab.extraction.construct",X.header+dedent(X.facts+X.inserted_index+X.suffix),X.selected);
 const finish=D(S,S.theorem).body;put("518ab.mu_bound",finish.includes("have muBound := entrance.2.1"));put("518ab.mu_case_internal",finish.includes("by_cases muZero : carry e (L - (i + 2 * count - 2)) = 0"));
 const deps=JSON.parse(B[M.aliases["S_MEMBER:DEPENDENCIES.json"]]),cdeps=JSON.parse(B[M.aliases["C_MEMBER:DEPENDENCIES.json"]]);
 put("history.c356_pending_at_518_construction",deps.parent.independent_peer.includes("PENDING_AT_CONSTRUCTION"));
 put("history.9a12_is_grandparent_only",deps.dominance.role.includes("Grandparent9a12"));
 put("contribution.Root_F_target",cdeps.contribution.includes("Root proposed the F18/10/9/1 target"));
 for(const[role,source]of[["DOM_PEER","9a12d86620eed573aa9e9fdc1e6dd5fc48acace8"],["UV_PEER","48a6d9ecae2ee8ae7309814d6c785763efc3c560"]]){
 const text=B[M.aliases[role+"_COMPLETE"]],whole=JSON.parse(text);
 for(const r of whole.records||whole.members){const id=H.ident(r.body);for(const f of fields)eq("dependency."+role+"."+r.path+"."+f,id[f],r.identity[f]);}
 put("dependency."+role+".exact_source",text.includes(source));
 }
 const passed=checks.filter(x=>x.pass).length;
 return{schema:"p196.independent_count_reflected_one_report.v1",status:passed===checks.length?"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED":"CHANGES_REQUESTED_SOURCE_API",selected:M.specs.map(S=>({source:ident(S.source),id:S.id})),total:checks.length,passed,failed:checks.length-passed,suites,records:checks,execution:{lean:false,native:false,host:false,provider:false,ref:false,scalar_enumeration:false},qualification:"Lexical source/API/identity comparisons only; mathematical source review is separate. No Lean elaboration, kernel acceptance, or whole-cone readiness."};
}
