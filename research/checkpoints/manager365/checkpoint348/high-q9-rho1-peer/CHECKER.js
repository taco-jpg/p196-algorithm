function independentRhoOneReview(B,M){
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
   const ad=V.source.adapter,donor=E.apiDecl(B[pin(ad.owner)],S.adapterOriginal,pin(ad.owner)),target=E.apiDecl(src,S.adapterSelected,S.source);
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

 const S=M.specs[0],src=B[S.source],A=JSON.parse(B[S.api]),V=JSON.parse(B[S.inverse]),D=n=>E.apiDecl(src,n,S.source);
 const core=D("actual_earlier_profile_impossible"),th=D(S.theorem),predicate=D(S.predicate),ad=V.source.adapter;
 eq("consumer.original_name",ad.name,S.adapterOriginal);
 eq("consumer.spans",ad.spans.length,3);
 eq("consumer.literal_copies",V.source.copies.length,7);
 eq("consumer.common_suffix",ad.original_suffix.replace(ad.removed_duplicate_B_destructuring,""),ad.selected_suffix);
 eq("consumer.selected_suffix",clean(core.declaration).slice(clean(core.declaration).indexOf(ad.common_suffix_start)),ad.selected_suffix);
 eq("consumer.minimal_arity",core.arity,19);
 put("consumer.no_four_inlet_binders",!/(?:bLow|bBack|cLow|cBack|HighNineBothEInletData|HighNineReflectedOneData)/.test(core.header));
 put("consumer.exact_earlier_binder",core.binders.includes("(earlier : HighNineRhoOneEarlierData L W P J a r u v q h p g b c e s)"));
 for(const[id,first,last]of[
 ["B_original_before_cell1","rcases old.1.1.2.2.1","have bAtOne"],
 ["B1_relation_before_A1_exclusion","have aOneRelation","have aOneNotEight"],
 ["A1_exclusion_before_boundary","have aOneNotEight","have awayFromOne"],
 ["boundary_before_positive","have awayFromOne","have previousPositive"],
 ["positive_before_UV","have previousPositive","have uPorts :="],
 ["positive_before_Awindow","have previousPositive","have actualA :="],
 ["A0_before_earlier_positive","have aZero","have earlierPositive"],
 ["earlier_positive_before_Acell","have earlierPositive","have aEarlier :="],
 ["earlier_positive_before_Aprior","have earlierPositive","have aPrior :="],
 ["prior_floor_before_lower","have priorFloor","have rLower"],
 ["U_recurrence_before_upper","have uPrior","have rUpper"]])put("order."+id,core.body.indexOf(first)>=0&&core.body.indexOf(last)>core.body.indexOf(first));
 for(const[id,span]of[
 ["B1_actual_map","rw [mapB 1 (by omega), bOne] at bAtOne"],
 ["B1_identity","a 1 + 9 * (carry b 1 + carry b (L - 2)) = 18"],
 ["A1_not_eight","have aOneNotEight : a 1 ≠ 8"],
 ["boundary_uses_actual_A8","simpa only [atOne] using aNow"],
 ["positive_derived","have previousPositive : 0 < s - 3 := by omega"],
 ["same_original_high_record","widthQ au av aq endU endV endQ mapU mapV mapQ last"],
 ["R_previous_ports","r (s - 3) = 8 ∧ carry r (s - 3) = 0 ∧ carry r (W - (s - 3)) = 0"],
 ["A_shape","a (s - 4) = 6 + 9 * carry a (s - 3)"],
 ["A_reflected_shape","carry a (L - (s - 4)) = carry a (s - 3)"],
 ["B0_genuine","rw [mapB 0 (by omega), bZero] at bStart"],
 ["A0_bound","have aZero : 10 ≤ a 0 ∧ a 0 ≤ 11"],
 ["R_lower","have rLower : 5 ≤ r (s - 4)"],
 ["R_upper","have rUpper : r (s - 4) ≤ 4"]])put("math_span."+id,core.body.includes(span));
 put("public.exact_new_claim",compact(predicate.body).endsWith("∧(us=1→rs=0→carryrs≠1)"));
 put("public.only_existing_subcase",th.body.includes("intro one zero rho"));
 put("public.earliest_projection",th.body.includes("have earlier := data.1.1.1.1.1.2.2 one zero rho"));
 put("public.same_supplied_index",th.body.includes("(i + 2 * count) old earlier"));
 put("public.no_guard_premise_in_added_branch",!/(?:bLow|bBack|cLow|cBack)/.test(th.body));
 const earlier=A.supplied_and_used_contracts.find(x=>x.name==="HighNineRhoOneEarlierData");
 eq("earlier.exact_owner",pin(earlier.owner),"328de4f057b486878265e52e2b69e47be16951fa");
 put("earlier.positive_and_room",compact(earlier.body).startsWith("3≤s∧s+1<J∧"));
 put("earlier.real_A8",earlier.body.includes("a (s - 2) = 8"));
 const chain=[
 ["HighNineFourInletExcludedData","HighNineReflectedOneData"],
 ["HighNineReflectedOneData","HighNineZeroReflectedCountData"],
 ["HighNineZeroReflectedCountData","HighNineAncestorDominanceData"],
 ["HighNineAncestorDominanceData","HighNineAncestorEntranceData"],
 ["HighNineAncestorEntranceData","HighNineAncestorData"]];
 for(const[name,parent]of chain){const d=A.supplied_and_used_contracts.find(x=>x.name===name);put("earlier.projection."+name,compact(d.body).startsWith(parent));}
 const ancestor=A.supplied_and_used_contracts.find(x=>x.name==="HighNineAncestorData");
 put("earlier.final_conditional",ancestor.body.includes("HighNineRhoOneEarlierData"));
 const parentDecision=JSON.parse(B[M.aliases.PARENT_DECISION]);
 eq("parent.closed_source",parentDecision.selected.source.git_blob,S.parentSource);
 put("parent.scope_only",parentDecision.status.includes("UNCOMPILED"));
 const parentComplete=JSON.parse(B[M.aliases.PARENT_PEER_COMPLETE]);
 for(const x of parentComplete.records)for(const f of fields)eq("parent.peer_member."+x.path+"."+f,H.ident(x.body)[f],x.identity[f]);
 const passed=checks.filter(x=>x.pass).length;
 return{schema:"p196.independent_rho_one_report.v1",status:passed===checks.length?"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED":"CHANGES_REQUESTED_SOURCE_API",selected:ident(S.source),total:checks.length,passed,failed:checks.length-passed,suites,records:checks,execution:{lean:false,native:false,host:false,provider:false,ref:false,scalar_enumeration:false},qualification:"Source/API identity checks support the separately recorded mathematical review. No native or whole-Q9 exclusion claim."};
}
