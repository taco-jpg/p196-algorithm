function independentChronologyReview(B,M){
 const H=Function(B[M.hashHelper])(),Z=JSON.parse(B[M.lexicalHelpers]),E=Function(Z.E+";return {apiDecl};")(),R=Function(Z.R+";return {maskLeanPreservingLength};")(),P=Function(B[M.auditReader])();
 const checks=[],put=(id,pass)=>checks.push({id,pass:!!pass}),eq=(id,x,y)=>put(id,JSON.stringify(x)===JSON.stringify(y)),pin=x=>typeof x==="string"?x:x.git_blob;
 const fields=["bytes","sha256","git_blob"],cache={},ident=p=>cache[p]||(cache[p]=H.ident(B[p]));
 const esc=s=>s.replace(/[.*+?^${}()|[\]\\]/g,"\\$&"),compact=s=>R.maskLeanPreservingLength(s).replace(/\s+/g,""),clean=s=>s.slice(0,R.maskLeanPreservingLength(s).trimEnd().length).trimEnd();
 const unwrap=s=>{s=compact(s);while(s[0]==="("&&s.at(-1)===")"){let depth=0,ok=true;for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;if(s[i]===")")depth--;if(!depth&&i<s.length-1){ok=false;break;}}if(!ok)break;s=s.slice(1,-1);}return s;};
 const count=xs=>{const direct=xs.filter(x=>new RegExp("^exact @?"+esc(x.query)+"(?:\\s|$)").test(x.proof)).length;return[xs.length,xs.reduce((a,x)=>a+x.args.length,0),xs.length-direct,xs.filter(x=>/^(?:exact\s+)?(?:Iff\.rfl|rfl)$/.test(x.proof.trim())).length];};
 const decl=(owner,d)=>{if(d.qualified!=="DecimalDigits.carry")return E.apiDecl(B[owner],d.name,owner);const pattern=/^def carry \(q : Nat → Nat\) : Nat → Nat\n  \| 0 => 0\n  \| i \+ 1 => \(q i \+ carry q i\) \/ 10/m,m=B[owner].match(pattern);if(!m)throw Error("exact carry declaration missing");return{name:"carry",qualified:"DecimalDigits.carry",kind:"def",header:"def carry (q : Nat → Nat) : Nat → Nat",binders:"(q : Nat → Nat)",type:"Nat → Nat",args:["q"],arity:1,body:null,declaration:m[0],offset:m.index};};
 for(const x of M.inputs){put("input."+x.identity.git_blob+".present",typeof B[x.identity.git_blob]==="string");for(const f of fields)eq("input."+x.identity.git_blob+"."+f,ident(x.identity.git_blob)[f],x.identity[f]);}
 const A=JSON.parse(B[M.api]),V=JSON.parse(B[M.inverse]),allFull=P.blocks(B[M.selected.full]),residueFull=P.blocks(B[M.residue.full]),parentFull=P.blocks(B[M.parentFull]),fullByRole={selected:allFull,residue:residueFull};
 eq("own.selected.count",A.own_declarations.length,10);eq("own.residue.count",A.residue_declarations.length,13);eq("used.count",A.supplied_and_used_contracts.length,80);
 const apiFields=["name","kind","qualified","header","binders","type","args","arity","body","declaration","offset"];
 for(const[role,ds]of[["selected",A.own_declarations],["residue",A.residue_declarations],["used",A.supplied_and_used_contracts]])for(const d of ds){
  const owner=pin(d.owner),got=decl(owner,d);
  for(const f of apiFields)eq("api."+role+"."+d.qualified+"."+f,got[f],d[f]);
  if(role==="used"){
   const x=allFull.find(x=>x.query===d.qualified);put("used.audit."+d.qualified+".present",!!x);
   if(x){eq("used.audit."+d.qualified+".binders",compact(x.binders),compact(d.binders));eq("used.audit."+d.qualified+".args",x.args,d.args);
    if(d.qualified==="DecimalDigits.carry"){
     eq("used.audit.carry.body",compact(x.type),"DecimalDigits.carryq=(funn=>matchnwith|0=>0|i+1=>(qi+DecimalDigits.carryqi)/10)");
     eq("used.audit.carry.proof",compact(x.proof),"funextncasesn<;>rfl");
    }else if(d.kind==="def"&&compact(d.type)==="Prop"){
     eq("used.audit."+d.qualified+".body",unwrap(x.type.slice(x.type.indexOf("↔")+1)),unwrap(clean(d.body)));
     eq("used.audit."+d.qualified+".proof",x.proof,"exact Iff.rfl");
    }else if(d.kind==="def"){
     const at=x.type.indexOf("=");eq("used.audit."+d.qualified+".lhs",compact(x.type.slice(0,at)),d.qualified+d.args.join(""));
     eq("used.audit."+d.qualified+".body",unwrap(x.type.slice(at+1)),unwrap(clean(d.body)));eq("used.audit."+d.qualified+".proof",x.proof,"exact rfl");
    }else{eq("used.audit."+d.qualified+".type",compact(x.type),compact(d.type));eq("used.audit."+d.qualified+".proof",compact(x.proof).replace(/^exact@/,"exact"),"exact"+d.qualified+d.args.join(""));}}
  }
 }
 for(const role of["residue","selected"]){
  const S=M[role],src=B[S.source],pub=P.blocks(B[S.public]),full=fullByRole[role],prior=role==="residue"?parentFull:residueFull,meta=role==="residue"?A.intermediate:A.selected;
  eq(role+".public.counts",count(pub),S.expected.public);eq(role+".full.counts",count(full),S.expected.full);
  const queries=body=>[...body.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
  eq(role+".public.axiom_inventory",queries(B[S.public]),pub.map(x=>x.query));eq(role+".full.axiom_inventory",queries(B[S.full]),full.map(x=>x.query));eq(role+".source.axiom_inventory",queries(src),S.publicNames);
  for(const[key,p]of[["source",S.source],["public_audit",S.public],["full_audit",S.full]])for(const f of fields)eq(role+".selected."+key+"."+f,meta[key][f],ident(p)[f]);
  for(const[i,name]of S.publicNames.entries()){
   const d=E.apiDecl(src,name,S.source),x=pub[i];eq(role+".public."+name+".query",x.query,d.qualified);eq(role+".public."+name+".binders",x.binders,d.binders);eq(role+".public."+name+".args",x.args,d.args);
   if(d.kind==="def"){eq(role+".public."+name+".body",unwrap(x.type.slice(x.type.indexOf("↔")+1)),unwrap(clean(d.body)));eq(role+".public."+name+".proof",x.proof,"exact Iff.rfl");}
   else{eq(role+".public."+name+".type",x.type,d.type);eq(role+".public."+name+".proof",x.proof,"exact "+d.qualified+" "+d.args.join(" "));}
   put(role+".public."+name+".own_namespace",x.opens.includes(S.namespace));put(role+".source."+name+".print",src.includes("#print axioms "+name));eq(role+".full.own."+name,full[prior.length+i].block,x.block);
  }
  eq(role+".full.delta",full.length-prior.length,pub.length);for(const[i,x]of prior.entries())eq(role+".full.literal_parent."+i,full[i].block,x.block);
  put(role+".full.parent_bytes",B[S.full].includes(B[S.parentFull]));eq(role+".imports",(src.match(/^import\s+\S+/gm)||[]).map(x=>x.slice(7)),S.imports);
  for(const p of[S.public,S.full])put(role+".audit.import."+p,B[p].startsWith("import P196."+S.namespace+"\n"));
  for(const line of src.match(/^open .+$/gm)||[])for(const p of[S.public,S.full])put(role+".audit.open."+p+"."+line,B[p].includes(line+"\n"));
  const th=E.apiDecl(src,S.theorem,S.source),parent=E.apiDecl(B[S.parentSource],S.parentTheorem,S.parentSource);
  eq(role+".original17.binders",th.binders,parent.binders);eq(role+".original17.args",th.args,parent.args);eq(role+".original17.arity",th.arity,17);
  put(role+".whole_parent_first",compact(th.type).startsWith("("+compact(parent.type)+")∧"));put(role+".data_parent_first",compact(E.apiDecl(src,S.predicate,S.source).body).startsWith(S.parentPredicate));
  eq(role+".parent_call_once",(th.body.match(new RegExp("\\b"+S.parentTheorem+"\\b","g"))||[]).length,1);
  put(role+".retained_first",th.body.includes("refine ⟨retained, ?_⟩"));put(role+".same_supplied_count",th.body.includes("retained.2 k positiveK before i highExit count positive bounded walk nine"));
  put(role+".no_new_return",!/\b(?:FirstGReturn|PostReturn)\b/.test(R.maskLeanPreservingLength(th.type)));
  for(const bad of[/\bsorry\b/,/\badmit\b/,/\bby_contra\b/,/\bnative_decide\b/,/^axiom\s/m,/^import Mathlib/m])put(role+".token."+String(bad),!bad.test(R.maskLeanPreservingLength(src)));
  let forward=V[role].template,reverse=src;eq(role+".copies.count",V[role].copies.length,S.expected.copies);
  for(const c of V[role].copies){const owner=pin(c.owner),donor=E.apiDecl(B[owner],c.name,owner),own=E.apiDecl(src,c.name,S.source);
   eq(role+".copy."+c.name+".donor",clean(donor.declaration),c.declaration);eq(role+".copy."+c.name+".target",clean(own.declaration),c.declaration);
   eq(role+".copy."+c.name+".placeholder_once",forward.split(c.placeholder).length-1,1);forward=forward.replace(c.placeholder,c.declaration);
   eq(role+".copy."+c.name+".span_once",reverse.split(c.declaration).length-1,1);reverse=reverse.replace(c.declaration,c.placeholder);
   for(const f of fields)eq(role+".copy."+c.name+".identity."+f,H.ident(c.declaration)[f],c.identity[f]);
  }
  const pt=V[role].parent_type,pd=E.apiDecl(B[pin(pt.owner)],pt.name,pin(pt.owner));eq(role+".parent_type.owner",pin(pt.owner),S.parentSource);eq(role+".parent_type.body",pd.type,pt.body);
  eq(role+".parent_type.placeholder_once",forward.split(pt.placeholder).length-1,1);eq(role+".parent_type.source_once",reverse.split(pt.body).length-1,1);
  forward=forward.replace(pt.placeholder,pt.body);reverse=reverse.replace(pt.body,pt.placeholder);eq(role+".inverse.forward",forward,src);eq(role+".inverse.reverse",reverse,V[role].template);
 }
 const gen=Function("return "+B[M.generator])()({helper:B[M.generatorHelper],parser_carrier:B[M.generatorParserCarrier],source:B[M.selected.source],residue_source:B[M.residue.source],parent_full:B[M.parentFull]});
 for(const[k,p]of[["publicBody",M.selected.public],["fullBody",M.selected.full],["residuePublic",M.residue.public],["residueFull",M.residue.full]])eq("generated."+k,gen[k],B[p]);
 for(const[k,j]of[["residueSection","residue_section"],["selectedSection","selected_section"]])for(const f of fields)eq("generated."+k+"."+f,H.ident(gen[k])[f],V.audits[j][f]);
 const special=allFull.filter(x=>!/^(?:exact\s+)?(?:Iff\.rfl|rfl)$/.test(x.proof.trim())&&!new RegExp("^exact @?"+esc(x.query)+"(?:\\s|$)").test(x.proof)).map(x=>x.query).sort();
 eq("body_assertion.extra_six",special,["DecimalDigits.carry","Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits","SevenColumnProjection.segment","OverflowCarryNormalization.iterPairs","Agent124.CodeCert.lookupC","Direct196Nongrowth.TwoEntryTenShiftedPhaseCore.IntervalSum"].sort());
 const source=B[M.selected.source],D=n=>E.apiDecl(source,n,M.selected.source),th=D(M.selected.theorem),core=D("actual_rho_zero_chronology_impossible");
 for(const[id,span]of[
 ["same_rho","have rho := (data.1.2 one zero).1"],["same_ra","rhoOneData.1.1.1.1.1.1.1"],["initial_h","have hStart : h i = 9 := highExit.1.1.1"],["h0","have hZero : h 0 = 3 := ports.1"],["h1","have hOne : h 1 = 4 := ports.2.1"],
 ["start_room","have startAtLeastTwo : 2 ≤ i := by"],["s_room","have four : 4 ≤ i + 2 * count := by omega"],["last_count","have last := walk (count - 1) (by omega)"],["last_index","i + 2 * (count - 1) = i + 2 * count - 2"],["use_last","old ra last.1 four one zero rho"]])put("chronology.endpoint."+id,th.body.includes(span));
 for(const[id,span]of[
 ["prior_digit","(high_nine_prior_digit L W P a r u v q h p g s ra).2 one zero"],["a_early","a (s - 2) = 7 + 9 * carry a (s - 1)"],["r_ports","carry r (s - 1) = 1 ∧ carry r (W - (s - 1)) = 0"],["same_system","rcases old.1.1.1 with"],
 ["u_in","carry u (s - 1) = 0"],["saved_last","have savedLast := last"],["u_early","u (s - 2) = 1"],["r_current","r (s - 2) = 10 ∧ carry r (s - 2) = 1"],["a_previous_cell","folded_carry_transition a L (s - 3)"],["both_quotients","have previousLow := aPrevious.1\n    have previousBack := aPrevious.2"],
 ["a_earlier","a (s - 3) = 3 + 9 * carry a (s - 2)"],["saved_uv","mapU mapV mapQ savedLast"],["r_earlier","r (s - 3) = 18 ∧ carry r (s - 3) = 0"],["prior_bound","actual_prior_digit_bounds L W a r (s - 2)"],["final_substitution","rw [priorIndex, rEarlier.1, aEarlier.1] at actualBound"]])put("chronology.proof."+id,core.body.includes(span));
 put("chronology.no_residue_premise",!core.binders.includes("RegularAncestorCompatibility"));put("chronology.no_new_public_rho",!th.binders.includes("rho"));put("chronology.public_restriction",compact(D(M.selected.predicate).body).endsWith("(us=1→rs≠0)"));
 const rsrc=B[M.residue.source],RD=n=>E.apiDecl(rsrc,n,M.residue.source),rth=RD(M.residue.theorem),rCore=RD("regular_ancestor_cells"),rDef=RD("HighNineRegularAncestorCompatibility");
 for(const[id,span]of[["shared_second","old.2.1 old.2.2.1 profile regular fRoom"],["center","supplied_exit_center_bound W P q h p g k context.1 (by omega) before"],["width","have widthF := old.2.2.1.1"],["room","have fRoom : i + 2 * count + 1 < J := by omega"]])put("residue.endpoint."+id,rth.body.includes(span));
 for(const[id,span]of[["current_c","actual_ng_cell L c s"],["following_c","actual_ng_cell L c (s + 1)"],["current_e","actual_ng_cell L e s"],["following_e","actual_ng_cell L e (s + 1)"],["full_f","actual_a_window J L f e s"],["c_not9","have cNotNine : c s ≠ 9"],["c_next_not9","have cNextNotNine : c (s + 1) ≠ 9"],["retained_c","retainedC, retainedCNext, retainedE, retainedENext"],["full_f_window","fWindow, epsilonBound, etaBound"],["both_emissions","currentEmit, followingEmit"],["residue","have residue :"]])put("residue.proof."+id,rCore.body.includes(span));
 put("residue.conditional_regular",RD(M.residue.predicate).body.includes("b s = 4 + 10 * carry b (s - 1) →"));put("residue.full_window",rDef.body.includes("ActualAGrowingWindow J L f e s"));put("residue.mod4",rDef.body.includes(") % 4 ="));put("residue.same_boundaries",rDef.body.includes("carry b (s - 1) + carry c s + carry c (s + 1)"));
 if(M.author){
  const C=JSON.parse(B[M.author.complete]),Q=JSON.parse(B[M.author.receipt]),rs=C.records||C.members;
  eq("author.members",rs.length,M.author.memberCount);
  const decision=JSON.parse(B[M.author.decision]);eq("author.selected.source",pin(C.selected.source),M.selected.source);eq("author.intermediate.source",pin(C.intermediate.source),M.residue.source);
  put("author.native_field",decision.execution!==null&&typeof decision.execution==="object"&&Object.prototype.hasOwnProperty.call(decision.execution,"native"));eq("author.native_exact",decision.execution.native,false);put("author.status_uncompiled",decision.status.includes("UNCOMPILED"));
  for(const r of rs){const id=H.ident(r.body);for(const f of fields)eq("author.member."+r.path+"."+f,id[f],r.identity[f]);eq("author.member."+r.path+".standalone",B[r.identity.git_blob],r.body);}
  for(const f of fields)eq("author.receipt."+f,Q.complete[f],ident(M.author.complete)[f]);
  const report=JSON.parse(B[M.author.report]);eq("author.report.total",report.total,M.author.checkCount);eq("author.report.passed",report.passed,M.author.checkCount);eq("author.report.failed",report.failed,0);put("author.report.records",report.records.every(x=>x.pass));
 }
 const parentC=JSON.parse(B[M.parentPeerComplete]);for(const r of parentC.records){const id=H.ident(r.body);for(const f of fields)eq("closed_parent."+r.path+"."+f,id[f],r.identity[f]);}
 const failed=checks.filter(c=>!c.pass);return{schema:"p196.independent_rho_zero_chronology_report.v1",status:failed.length?"CHANGES_REQUESTED_SOURCE_DATA":M.author?"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED":"SOURCE_API_PASS_AUTHOR_CUSTODY_PENDING_UNCOMPILED",selected:ident(M.selected.source),intermediate:ident(M.residue.source),total:checks.length,passed:checks.length-failed.length,failed:failed.length,records:checks,execution:{cloud_javascript_source_data:true,lean:false,native:false,host:false,provider:false,ref:false,scalar_enumeration:false},qualification:"Independent source/API/identity comparisons. Mathematical inspection is separately recorded. No native acceptance or whole high-Q9 exclusion."};
}
