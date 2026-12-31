function independentRhoZeroBReview(B,M){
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
   if(role==="used"){const x=full.find(x=>x.query===d.qualified);put(t+".audit."+d.qualified+".present",!!x);if(x){eq(t+".audit."+d.qualified+".binders",compact(x.binders),compact(d.binders));eq(t+".audit."+d.qualified+".args",x.args,d.args);if(d.kind==="def"){if(compact(d.type)==="Prop")eq(t+".audit."+d.qualified+".body",unwrap(x.type.slice(x.type.indexOf("↔")+1)),unwrap(clean(d.body)));else{const at=x.type.indexOf("=");eq(t+".audit."+d.qualified+".function_lhs",compact(x.type.slice(0,at)),d.qualified+d.args.join(""));eq(t+".audit."+d.qualified+".function_body",unwrap(x.type.slice(at+1)),unwrap(clean(d.body)));eq(t+".audit."+d.qualified+".function_proof",x.proof,"exact rfl");}}else{eq(t+".audit."+d.qualified+".type",compact(x.type),compact(d.type));eq(t+".audit."+d.qualified+".application",compact(x.proof).replace(/^exact@/,"exact"),"exact"+d.qualified+d.args.join(""));}}}
  }

  for(const[i,name]of S.publicNames.entries()){
   const d=E.apiDecl(src,name,S.source),x=pub[i];
   eq(t+".public."+name+".query",x.query,d.qualified);eq(t+".public."+name+".binders",x.binders,d.binders);eq(t+".public."+name+".args",x.args,d.args);
   if(d.kind==="def"){eq(t+".public."+name+".body",unwrap(x.type.slice(x.type.indexOf("↔")+1)),unwrap(clean(d.body)));eq(t+".public."+name+".proof",x.proof,"exact Iff.rfl");}
   else{eq(t+".public."+name+".type",x.type,d.type);eq(t+".public."+name+".proof",x.proof,"exact "+d.qualified+" "+d.args.join(" "));}
   put(t+".public."+name+".namespace",x.opens.includes(S.namespace));put(t+".source."+name+".print",src.includes("#print axioms "+name));
   eq(t+".full_new."+name,full[prior.length+S.donorCount+i].block,x.block);
  }
  eq(t+".full_delta",full.length-prior.length,S.donorCount+pub.length);
  const donor=P.blocks(B[S.donorPublic]);eq(t+".donor_count",donor.length,S.donorCount);
  for(const[i,x]of donor.entries())eq(t+".literal_donor."+i+"."+x.query,full[prior.length+i].block,x.block);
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
  if(V.source.parent_type){
   const pt=V.source.parent_type,pd=E.apiDecl(B[pin(pt.owner)],pt.name,pin(pt.owner));
   eq(t+".parent_type.owner",pin(pt.owner),S.parentSource);
   eq(t+".parent_type.literal",pd.type,pt.body);
   eq(t+".parent_type.placeholder_once",forward.split(pt.placeholder).length-1,1);
   eq(t+".parent_type.source_once",reverse.split(pt.body).length-1,1);
   forward=forward.replace(pt.placeholder,pt.body);
   reverse=reverse.replace(pt.body,pt.placeholder);
  }
  eq(t+".inverse.forward",forward,src);eq(t+".inverse.reverse",reverse,V.source.template);

  const role=S.authorRole,helper=B[M.aliases[role+"_INPUT:helper"]],pc=B[M.aliases[role+"_INPUT:parser_carrier"]],parser=pc.slice(0,pc.indexOf("\nfunction "))+"\n";
  const gen=Function("return "+B[S.generator])()({source:src,source_identity:ident(S.source),parent_full:B[S.parentFull],donor_public:B[S.donorPublic],helper,parser});
  eq(t+".generated_public",gen.publicBody,B[S.public]);eq(t+".generated_full",gen.fullBody,B[S.full]);
  for(const f of fields)eq(t+".section."+f,H.ident(gen.section)[f],V.audits.own_section_identity[f]);
  for(const f of fields)eq(t+".donor_section."+f,H.ident(gen.donorSection)[f],V.audits.donor_section_identity[f]);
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
 const th=D(S.theorem),profile=D("HighNineRhoZeroBProfile"),core=D("ten_nine_five_from_window"),data=D(S.predicate);
 eq("donor.five_helpers",V.source.copies.length,5);
 for(const x of V.source.copies)eq("donor.exact_owner."+x.name,pin(x.owner),S.donorSource);
 put("profile.full_window_first",compact(profile.body).startsWith("ActualBInverseWindowLabs∧"));
 put("data.full_parent_first",compact(data.body).startsWith("HighNineRhoOneExcludedData"));
 put("rho.not_added_binder",!th.binders.includes("rho"));
 for(const[id,span]of[
 ["notOne","have notOne := data.2 one zero"],
 ["RA_projection","data.1.1.1.1.1.1.1"],
 ["original_disjunction","have profiles := conditional one zero"],
 ["reject_only_rho1","False.elim (notOne second.1)"],
 ["same_incoming","EightAcceptedIncoming L a b := old.1.1.2.2.1"],
 ["inherited_room","incoming (by omega) room"],
 ["same_index","actual_b_inverse_window L a b (i + 2 * count)"],
 ["full_rho0_profile","Or.inl ⟨rho, ten, aNine, five, aLow, aOuter, aOut, aBack, aInner, aNext⟩"],
 ["actual_targets","window ten aNine five"]])put("public."+id,th.body.includes(span));
 for(const[id,span]of[
 ["A_targets","a (s - 1) = 10 ∧ a s = 9 ∧ a (s + 1) = 5"],
 ["bit_bounds","carry b (s - 1) ≤ 1 ∧ carry b s ≤ 1"],
 ["previous_outer","carry b (L - (s - 1)) = carry b s"],
 ["previous_inner","carry b (L - s) = carry b (s - 1)"],
 ["previous_value","b (s - 1) + carry b (s - 1) = 5 + 10 * carry b s"],
 ["following_value","b (s + 1) = 2 + 10 * (1 - carry b s)"],
 ["middle_inner","carry b (L - (s + 1)) = 1 - carry b s"],
 ["following_out","carry b (s + 2) = 1 - carry b s"],
 ["regular_value","b s = 4 + 10 * carry b (s - 1)"],
 ["regular_out","carry b (s + 1) = carry b (s - 1)"],
 ["regular_back","carry b (L - (s + 2)) = 1 - carry b (s - 1)"],
 ["exception_value","b s = 9 ∧ carry b (s - 1) + carry b s = 1"],
 ["exception_out","carry b (s + 1) = carry b s"],
 ["exception_back","carry b (L - (s + 2)) = 1 - carry b s"]])put("profile."+id,profile.body.includes(span));
 for(const[id,span]of[
 ["retains_window","have retained := window"],
 ["previous10","rw [ten] at previous"],
 ["current9","rw [nine] at current"],
 ["following5","rw [five] at following"],
 ["previous_exception","have impossible : 10 = 9 := exceptional.1"],
 ["following_exception","have impossible : 5 = 9 := exceptional.1"],
 ["both_middle_modes","rcases cmodes with regular | exceptional"],
 ["middle_exception_fields","rcases exceptional with ⟨_output, coefficient, opposite, ordinary, inner⟩"],
 ["middle_regular_constructor","exact Or.inl ⟨by omega, by omega, by omega⟩"],
 ["middle_exception_constructor","exact Or.inr ⟨coefficient, by omega, ordinary, by omega⟩"]])put("proof."+id,core.body.includes(span));
 const w=E.apiDecl(B[S.donorSource],"ActualBInverseWindow",S.donorSource);
 for(const span of["0 < s ∧ s + 1 < L","EightAcceptedIncoming L a b","(carry b s) (carry b (L - s))","(carry b (s + 1)) (carry b (L - (s + 1)))","(carry b (s + 2)) (carry b (L - (s + 2)))"])put("window."+span,w.body.includes(span));
 const ra=A.supplied_and_used_contracts.find(x=>x.name==="HighNineRAData");
 put("room.parent_exact",ra.body.includes("s + 1 < L"));
 const nativeExpected=[["parent_peer_decision",false],["four_inlet_peer_decision",false],["donor_peer_decision",0]];
 for(const[key,expected]of nativeExpected){const pp=M.aliases["Z_INPUT:"+key];put("schema."+key+".input_alias_required",typeof pp==="string");if(pp){const d=JSON.parse(B[pp]);put("schema."+key+".required",d.execution!==null&&typeof d.execution==="object"&&Object.prototype.hasOwnProperty.call(d.execution,"native"));eq("schema."+key+".exact",d.execution.native,expected);put("schema."+key+".source_only",d.status.includes("UNCOMPILED"));}}
 const correction=JSON.parse(B[M.aliases["Z_MEMBER:SCHEMA_CORRECTION.json"]]);
 let forward=B[correction.initial_checker.git_blob],reverse=B[correction.selected_checker.git_blob];
 for(const[i,x]of correction.spans.entries()){eq("schema.forward_unique."+i,forward.split(x.before).length-1,1);forward=forward.replace(x.before,x.after);eq("schema.reverse_unique."+i,reverse.split(x.after).length-1,1);reverse=reverse.replace(x.after,x.before);}
 eq("schema.forward",forward,B[correction.selected_checker.git_blob]);eq("schema.reverse",reverse,B[correction.initial_checker.git_blob]);
 const initial=JSON.parse(B[correction.initial_report.git_blob]),intermediate=JSON.parse(B[correction.superseded_intermediate.report.git_blob]);
 eq("history.initial_count",[initial.total,initial.passed,initial.failed],[7041,7040,1]);
 eq("history.intermediate_count",[intermediate.total,intermediate.passed,intermediate.failed],[7041,7041,0]);
 eq("schema.selected_checker_pin",correction.selected_checker.git_blob,S.authorChecker);
 const parent=JSON.parse(B[M.aliases.PARENT_DECISION]);eq("parent.closed_source",parent.selected.source.git_blob,S.parentSource);
 for(const role of["PARENT_PEER_COMPLETE","Z_INPUT:donor_peer_complete"]){const c=JSON.parse(B[M.aliases[role]]);for(const x of c.records)for(const f of fields)eq(role+"."+x.path+"."+f,H.ident(x.body)[f],x.identity[f]);}
 const passed=checks.filter(x=>x.pass).length;
 return{schema:"p196.independent_rho_zero_B_report.v1",status:passed===checks.length?"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED":"CHANGES_REQUESTED_SOURCE_API",selected:ident(S.source),total:checks.length,passed,failed:checks.length-passed,suites,records:checks,execution:{lean:false,native:false,host:false,provider:false,ref:false,scalar_enumeration:false},qualification:"Exact source/API/identity comparisons; mathematical inspection is separately recorded. No native acceptance or whole-Q9 exclusion."};
}
