function independentFourInletReview(B,M){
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
  if(V.source.adapter){
   const ad=V.source.adapter,donor=E.apiDecl(B[pin(ad.owner)],"crossed_e_inlet_outputs",pin(ad.owner)),target=E.apiDecl(src,"both_e_one_inlet_outputs",S.source);
   eq(t+".adapter.original_donor",clean(donor.declaration),ad.original);
   eq(t+".adapter.selected_target",clean(target.declaration),ad.selected);
   let aForward=ad.original,aReverse=ad.selected;
   for(const [i,span] of ad.spans.entries()){
    eq(t+".adapter.forward_span."+i,aForward.split(span.before).length-1,1);
    aForward=aForward.replace(span.before,span.after);
   }
   for(const [i,span] of [...ad.spans].reverse().entries()){
    eq(t+".adapter.reverse_span."+i,aReverse.split(span.after).length-1,1);
    aReverse=aReverse.replace(span.after,span.before);
   }
   eq(t+".adapter.forward_exact",aForward,ad.selected);
   eq(t+".adapter.reverse_exact",aReverse,ad.original);
   eq(t+".adapter.placeholder_once",forward.split(V.source.adapter_placeholder).length-1,1);
   eq(t+".adapter.selected_once",reverse.split(ad.selected).length-1,1);
   forward=forward.replace(V.source.adapter_placeholder,ad.selected);
   reverse=reverse.replace(ad.selected,V.source.adapter_placeholder);
  }
  eq(t+".inverse.forward",forward,src);eq(t+".inverse.reverse",reverse,V.source.template);

  const role=S.authorRole,helper=B[M.aliases[role+"_INPUT:helper"]],pc=B[M.aliases[role+"_INPUT:parser_carrier"]],parser=pc.slice(0,pc.indexOf("\nfunction "))+"\n";
  const gen=Function("return "+B[S.generator])()({source:src,source_identity:ident(S.source),parent_full:B[S.parentFull],helper,parser});
  eq(t+".generated_public",gen.publicBody,B[S.public]);eq(t+".generated_full",gen.fullBody,B[S.full]);
  for(const f of fields)eq(t+".section."+f,H.ident(gen.section)[f],V.audits.own_section_identity[f]);
  const complete=JSON.parse(B[S.complete]),receipt=JSON.parse(B[S.receipt]);
  eq(t+".author_members",(complete.records||complete.members).length,S.expected.members);
  for(const r of complete.records||complete.members){const id=H.ident(r.body);for(const f of fields)eq(t+".member."+r.path+"."+f,id[f],r.identity[f]);eq(t+".member."+r.path+".standalone",B[r.identity.git_blob],r.body);}
  for(const f of fields)eq(t+".receipt."+f,receipt.complete[f],ident(S.complete)[f]);
  const report=JSON.parse(B[S.authorReport]);eq(t+".author_report.total",report.total,S.authorChecks);eq(t+".author_report.passed",report.passed,S.authorChecks);eq(t+".author_report.failed",report.failed,0);put(t+".author_report.records",report.records.every(x=>x.pass===true));
  const special=full.filter(x=>!/^(?:exact\s+)?(?:Iff\.rfl|rfl)$/.test(x.proof.trim())&&!new RegExp("^exact @?"+esc(x.query)+"(?:\\s|$)").test(x.proof)).map(x=>x.query).sort();
  eq(t+".complete_body_extra_six",special,["DecimalDigits.carry","Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits","SevenColumnProjection.segment","OverflowCarryNormalization.iterPairs","Agent124.CodeCert.lookupC","Direct196Nongrowth.TwoEntryTenShiftedPhaseCore.IntervalSum"].sort());
  suites[t]={start:begin,end:checks.length,total:checks.length-begin,passed:checks.slice(begin).filter(x=>x.pass).length};
 }

 const S=M.specs[0],src=B[S.source],A=JSON.parse(B[S.api]),D=n=>E.apiDecl(src,n,S.source);
 const ep=D("actual_both_e_profile").body,uv=D("actual_high_ten_previous_uv").body,core=D("actual_four_inlets_impossible").body,pred=D("HighNineFourInletExcludedData").body;
 for(const[id,body,first,last]of[
 ["room.E0_before_positive",ep,"have ePrevious","have previousPositive"],
 ["room.positive_before_profile_cells",ep,"have previousPositive","have both :="],
 ["room.profile_before_UV",core,"have previousPositive","have uPorts :="],
 ["UV.Q_modes_before_inverse",uv,"have qModes","have inverse :="],
 ["UV.actual_cells_before_inverse",uv,"have actualUV : TrueUVAt","have inverse :="],
 ["R.previous_ports_before_Awindow",core,"have rPorts","have actualA :="],
 ["room.B0_before_earlier_positive",core,"have aZero","have earlierPositive"],
 ["room.earlier_positive_before_Acell",core,"have earlierPositive","have aEarlier :="],
 ["room.earlier_positive_before_Aprior",core,"have earlierPositive","have aPrior :="],
 ["R.floor_before_lower",core,"have priorFloor","have rLower"],
 ["R.U_recurrence_before_upper",core,"have uPrior","have rUpper"]])put(id,body.indexOf(first)>=0&&body.indexOf(last)>body.indexOf(first));
 for(const[id,body,span]of[
 ["profile.mu_from_parent",ep,"have muOne := data.2 one zero rho bLow bBack cLow cBack"],
 ["profile.both_delta",ep,"e (s - 3) = 9 + carry a (s - 2)"],
 ["profile.public_delta_bound",D("HighNineBothEInletData").body,"carry a (s - 2) ≤ 1"],
 ["profile.public_delta_value",D("HighNineBothEInletData").body,"e (s - 3) = 9 + carry a (s - 2)"],
 ["UV.exact_inverse",uv,"true_uv_eight_seventeen_inverse W u v q (t - 1) actualUV qModes"],
 ["UV.actual_cuts",uv,"rw [nextIndex, uOrdinary, vOrdinary, uBack, vBack] at inverse"],
 ["R.existing_last",core,"widthQ au av aq endU endV endQ mapU mapV mapQ last"],
 ["R.full_previous_ports",core,"r (s - 3) = 8 ∧ carry r (s - 3) = 0 ∧ carry r (W - (s - 3)) = 0"],
 ["A.actual_shape",core,"a (s - 4) = 6 + 9 * carry a (s - 3)"],
 ["A.actual_reflection",core,"carry a (L - (s - 4)) = carry a (s - 3)"],
 ["B.true_head_cell",core,"actual_ng_cell L b 0 ab endB"],
 ["B.true_zero_carry",core,"have beginB : carry b 0 = 0 := rfl"],
 ["A.zero_bounds",core,"have aZero : 10 ≤ a 0 ∧ a 0 ≤ 11"],
 ["A.previous_floor",core,"10 * carry a (L - (s - 4 - 1)) ≤ a (s - 4 - 1) + carry a (s - 3)"],
 ["R.actual_lower",core,"have rLower : 5 ≤ r (s - 4)"],
 ["R.actual_upper",core,"have rUpper : r (s - 4) ≤ 4"],
 ["U.actual_ordinary",core,"rw [beforeNext, uPorts.2.1] at uPrior"],
 ["R.actual_next_ports",core,"rw [beforeNext, mapR (s - 4) (by omega), rPorts.2.1, rPorts.2.2] at rPrior"]])put(id,body.includes(span));
 put("scope.no_delta_zero_assumption",!core.includes("deltaZero"));
 put("scope.no_delta_case_selection",!core.includes("by_cases delta"));
 const excluded="¬ (carry b (s - 2) = 0 ∧ carry b (L - (s - 2)) = 0 ∧\n      carry c (s - 2) = 0 ∧ carry c (L - (s - 2)) = 0)";
 put("scope.exact_four_guard_conjunction",pred.includes(excluded));
 put("scope.retained_E_profile",pred.includes("HighNineBothEInletData L J a e s"));
 const correction=JSON.parse(B[M.aliases["F_MEMBER:PRIVATE_BINDER_CORRECTION.json"]]),initial=B[M.aliases["F_MEMBER:SOURCE_INITIAL.lean"]];
 const oldD=E.apiDecl(initial,correction.declaration,correction.before.git_blob),newD=D(correction.declaration);
 eq("binder.before_decl",clean(oldD.declaration),correction.before_declaration);
 eq("binder.after_decl",clean(newD.declaration),correction.after_declaration);
 let f=correction.before_declaration,r=correction.after_declaration;
 for(const[i,x]of correction.spans.entries()){eq("binder.forward_unique."+i,f.split(x.before).length-1,1);f=f.replace(x.before,x.after);eq("binder.reverse_unique."+i,r.split(x.after).length-1,1);r=r.replace(x.after,x.before);}
 eq("binder.forward",f,correction.after_declaration);eq("binder.reverse",r,correction.before_declaration);
 eq("binder.whole_source",initial.replace(correction.before_declaration,correction.after_declaration),src);
 eq("binder.proof_literal",oldD.body,newD.body);
 for(const name of S.publicNames){const x=E.apiDecl(initial,name,correction.before.git_blob),y=D(name);for(const field of["header","binders","type","args","body"])eq("binder.public."+name+"."+field,x[field],y[field]);}
 const parentDecision=JSON.parse(B[M.aliases.PARENT_DECISION]);
 eq("parent.closed_source",parentDecision.selected.source.git_blob,S.parentSource);
 put("parent.scope_only",parentDecision.status.includes("UNCOMPILED"));
 const parentComplete=JSON.parse(B[M.aliases.PARENT_PEER_COMPLETE]);
 for(const x of parentComplete.records)for(const f of fields)eq("parent.peer_member."+x.path+"."+f,H.ident(x.body)[f],x.identity[f]);
 const passed=checks.filter(x=>x.pass).length;
 return{schema:"p196.independent_four_inlet_report.v1",status:passed===checks.length?"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED":"CHANGES_REQUESTED_SOURCE_API",selected:ident(S.source),total:checks.length,passed,failed:checks.length-passed,suites,records:checks,execution:{lean:false,native:false,host:false,provider:false,ref:false,scalar_enumeration:false},qualification:"Source/API identity comparison only. The exact four-inlet mathematical review is separately recorded; the later guard-removal successor is outside scope."};
}
