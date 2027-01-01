"use strict";
return function check(I){
 const req=k=>{if(typeof I[k]!=="string")throw Error("Missing exact input "+k);return I[k];};
 const obj=k=>JSON.parse(req(k)),helpers=obj("HELPERS"),H=Function(helpers.H)();
 const E=Function(helpers.E+";return {apiDecl,binderArgs};")(),R=Function(helpers.R+";return {maskLeanPreservingLength};")(),P=Function(req("PARSER"))();
 const clean=s=>s.slice(0,R.maskLeanPreservingLength(s).trimEnd().length).trimEnd();
 const checks=[],same=(id,a,b)=>{const pass=JSON.stringify(a)===JSON.stringify(b);checks.push(pass?{id,pass}:{id,pass,actual:a,expected:b});};
 const yes=(id,x)=>same(id,Boolean(x),true);
 const must=(xs,p,label)=>{const ds=xs.filter(p);if(ds.length!==1)throw Error("Expected one "+label+"; got "+ds.length);return ds[0];};
 const api=obj("API"),pa=obj("PARENT_API"),source=req("SOURCE"),own=api.declarations,used=api.used_contracts,manifest=obj("INPUTS");
 const ownN=n=>must(own,d=>d.name===n,"own "+n),usedN=n=>must(used,d=>d.name===n,"used "+n);
 for(const x of manifest.inputs){const a=H.ident(req(x.role));for(const f of ["bytes","sha256","git_blob"])same("identity."+x.role+"."+f,a[f],x.identity[f]);}
 same("counts.own",own.length,9);same("counts.used",used.length,355);same("counts.total",own.length+used.length,364);
 same("counts.unique",new Set([...own,...used].map(d=>d.owner+":"+d.qualified)).size,364);
 same("source.identity",api.source,H.ident(source));same("public.identity",api.public,H.ident(req("PUBLIC")));same("full.identity",api.full,H.ident(req("FULL")));
 const fields=["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner"];
 const ownFields=[...fields,"offset","opens"],oldContracts=[...pa.used_contracts,...pa.declarations];
 same("parent.contract_count",oldContracts.length,355);
 for(let n=0;n<oldContracts.length;n++)for(const f of fields)same("parent.contract."+n+"."+f,used[n][f],oldContracts[n][f]);
 for(const d of own){const a=E.apiDecl(source,d.name,H.ident(source).git_blob,d.kind);a.body=clean(a.body);a.declaration=clean(a.declaration);for(const f of ownFields)same("own."+d.name+"."+f,d[f],a[f]);}
 let ownerCount=0;
 for(const role of manifest.direct_owner_roles){
  const body=req(role),sha=H.ident(body).git_blob,ds=used.filter(d=>d.owner===sha);yes("owner.used."+role,ds.length>0);
  for(const d of ds){ownerCount++;const a=E.apiDecl(body,d.name,sha,d.kind);a.body=clean(a.body);a.declaration=clean(a.declaration);for(const f of fields)same("owner."+role+"."+d.name+"."+f,d[f],a[f]);}
 }
 same("owners.files",manifest.direct_owner_roles.length,38);same("owners.contracts",ownerCount,226);
 const donor=req("PARENT_SOURCE");
 for(const c of api.copied_private){const a=E.apiDecl(donor,c.name,H.ident(donor).git_blob);same("donor."+c.name+".whole",ownN(c.name).declaration,clean(a.declaration));same("donor."+c.name+".record",c.donor_declaration,clean(a.declaration));}
 same("donor.count",api.copied_private.length,5);
 const pb=P.blocks(req("PUBLIC")),fb=P.blocks(req("FULL")),old=P.blocks(req("PARENT_FULL"));
 const tr=fb.filter(b=>b.proof==="exact Iff.rfl"||b.proof==="exact rfl").length,rec=fb.filter(b=>b.proof.startsWith("funext ")).length,con=fb.filter(b=>b.proof.startsWith("constructor")).length;
 same("public.inventory",[pb.length,pb.reduce((n,b)=>n+b.args.length,0),pb.filter(b=>b.proof==="exact Iff.rfl").length],[4,72,2]);
 same("full.inventory",[fb.length,fb.reduce((n,b)=>n+b.args.length,0),tr+rec+con],[623,7084,358]);same("full.body_partition",[tr,rec,con],[352,5,1]);
 same("full.parent_count",old.length,619);same("full.unique",new Set(fb.map(b=>b.query)).size,623);
 for(let n=0;n<old.length;n++){same("parent.audit."+n+".query",fb[n].query,old[n].query);same("parent.audit."+n+".whole",fb[n].block,old[n].block);}
 const publicOwn=own.filter(d=>!d.header.startsWith("private "));
 same("public.source_count",publicOwn.length,4);
 for(let n=0;n<publicOwn.length;n++){const d=publicOwn[n],b=pb[n];same("public."+n+".query",b.query,d.qualified);same("public."+n+".binders",b.binders,d.binders);same("public."+n+".args",b.args,d.args);same("full.addition."+n,fb[619+n].block,b.block);yes("public."+n+".namespace",b.opens.includes(d.namespace));}
 const gen=Function(req("GENERATOR"))()(I);same("generator.public",gen.public,req("PUBLIC"));same("generator.full",gen.full,req("FULL"));
 const inv=obj("INVERSE");
 same("inverse.source",inv.source.operations[0].text,source);same("inverse.source.empty",source.replace(inv.source.inverse[0].text,""),"");
 same("inverse.public",inv.public_audit.operations[0].text,req("PUBLIC"));same("inverse.public.empty",req("PUBLIC").replace(inv.public_audit.inverse[0].text,""),"");
 let forward=req("PARENT_FULL");for(const op of inv.full_audit.operations){if(op.op==="replace_prefix"){yes("inverse.forward.prefix",forward.startsWith(op.before));forward=op.after+forward.slice(op.before.length);}else if(op.op==="append_exact")forward+=op.text;else throw Error("Unknown forward op");}same("inverse.forward.full",forward,req("FULL"));
 let backward=req("FULL");for(const op of inv.full_audit.inverse){if(op.op==="remove_suffix_exact"){yes("inverse.backward.suffix",backward.endsWith(op.text));backward=backward.slice(0,-op.text.length);}else if(op.op==="replace_prefix"){yes("inverse.backward.prefix",backward.startsWith(op.before));backward=op.after+backward.slice(op.before.length);}else throw Error("Unknown inverse op");}same("inverse.backward.full",backward,req("PARENT_FULL"));

 const pred=ownN("EighteenPriorEightOneEarlierMiddleAt"),local=ownN("actual_prior_eight_one_earlier_middle"),data=ownN("SeventeenHighEighteenPriorEightOneEarlierMiddleData"),endpoint=ownN("seventeen_high_eighteen_prior_eight_one_earlier_middle");
 const parentPred=usedN("EighteenPriorEightOneDeltaOneAt"),parentData=usedN("SeventeenHighEighteenPriorEightOneDeltaOneData"),parentEnd=usedN("seventeen_high_eighteen_prior_eight_one_delta_one");
 const wholeArgs="L W P J a r u v q h p g b c e f";
 same("Original17.binders",endpoint.binders,parentEnd.binders);same("Original17.args",endpoint.args,parentEnd.args);same("Original17.arity",endpoint.arity,17);
 yes("Original17.whole_parent_first",endpoint.type.startsWith("("+parentEnd.type+") ∧"));
 same("endpoint.quantified_scope",data.body,parentData.body.replaceAll("EighteenPriorEightOneDeltaOneAt","EighteenPriorEightOneEarlierMiddleAt"));
 yes("endpoint.one_parent",endpoint.body.includes("have retained := seventeen_high_eighteen_prior_eight_one_delta_one\n    "+wholeArgs+" old"));
 yes("endpoint.complete_retained",endpoint.body.includes("refine ⟨retained, ?_⟩"));
 for(const fragment of [
  "intro k hk exited before i data","supplied.2 count positive bounded walk eighteen",
  "intro regularNine uOutZero vOutOne nextVFourteen kappa",
  "precursorSupply regularNine uOutZero vOutOne nextVFourteen kappa",
  "intro bHigh aFirst bFirst aLast cLow","priorSupply bHigh aFirst bFirst aLast cLow",
  "intro eightValue","intro qTen hNine","earlier.2 qTen hNine",
  "i (i + 2 * count) (3 + k) sameCuts"
 ])yes("endpoint.literal."+fragment,endpoint.body.includes(fragment));
 for(const [role,text]of [["SOURCE",source],["PUBLIC",req("PUBLIC")],["FULL",req("FULL")]]){
  yes("options."+role+".autoImplicit",text.includes("set_option autoImplicit false"));
  yes("options."+role+".async",text.includes("set_option Elab.async false"));
 }
 const masked=R.maskLeanPreservingLength(source);
 yes("source.no_proof_escape",!/\b(?:sorry|admit|axiom|native_decide|unsafe|by_contra)\b|Nat\.find/.test(masked));
 yes("source.no_new_transport",!/\b(?:one_ten_to_existing_exit|high_direct_flat_to_existing_exit|reversed_h_to_existing_exit)\b/.test(local.body));
 yes("source.no_new_actual_witness",!/obtain.*Canonical|canonical_unique|Classical\.choose/.test(local.body));
 const span=inv.hp_history_span,donorHP=E.apiDecl(req("R457_SOURCE"),span.name,span.owner);
 yes("HP_donor.before_literal",clean(donorHP.declaration).includes(span.before));
 const changed=span.before.replace(/s - 5|s - 6|currentNext|currentBand|nextFlat/g,x=>{if(!(x in span.changes))throw Error("Missing HP substitution "+x);return span.changes[x];});
 same("HP_donor.exact_shift",changed,span.after);yes("HP_donor.after_literal",local.body.includes(span.after));
 same("HP_donor.owner",span.owner,H.ident(req("R457_SOURCE")).git_blob);
 const sup=obj("SUPPLY"),scope=sup.scope,execution=sup.execution;
 same("supply.source",sup.source,api.source);same("supply.original17.binders",sup.original17.binders,endpoint.binders);same("supply.original17.args",sup.original17.args,endpoint.args);
 same("supply.original17.old_type",sup.original17.whole_parent_type,parentEnd.type);same("supply.original17.selected_type",sup.original17.selected_type,endpoint.type);
 same("supply.predicate.body",sup.predicate.whole_body,pred.body);
 same("supply.predicate.assembled",sup.predicate.outer_fields.join(" ∧\n  "),pred.body);
 same("supply.predicate.fields",sup.predicate.outer_fields.length,13);
 same("supply.predicate.first",sup.predicate.outer_fields[0],parentPred.name+" "+wholeArgs+" i s j");
 same("supply.proof_fields.length",sup.predicate.proof_fields.length,13);
 yes("supply.proof_fields.actual",local.body.endsWith("exact ⟨"+sup.predicate.proof_fields.join(",\n    ")+"⟩"));
 same("supply.quantified.whole",sup.quantified_endpoint.whole_body,data.body);
 for(const c of sup.owner_contracts){const u=usedN(c.name);for(const f of ["name","qualified","owner","header","type","body"])same("supply.owner."+c.name+"."+f,c[f],u[f]);}
 same("supply.tau",sup.actual_notation.tau,"carry b(s-8)");
 const before=(id,a,b)=>yes("order."+id,local.body.indexOf(a)>=0&&local.body.indexOf(a)<local.body.indexOf(b));
 before("room_before_first_HP_cell","have room : s + 1 < L","have nextHC := actual_ng_cell");
 before("room_before_Q_cell","have room : s + 1 < L","have qCell := actual_growing_cell");
 before("Q_ref_before_H_lower","have qEarlierRef := qEarlierCuts.2","have hLower : 7 ≤ h (s - 7)");
 before("H_lower_before_H9","have hLower : 7 ≤ h (s - 7)","have hNineEarlier : h (s - 7) = 9");
 before("H9_before_flat","have hNineEarlier : h (s - 7) = 9","have earlierFlat : FlatNineAt");
 before("flat_before_middle","have earlierFlat : FlatNineAt","have earlierMiddle :");
 before("middle_before_same_return","have earlierMiddle :","have sameReturn :");
 for(const [id,fragment]of [
 ["retained_phase_projection","have phaseData := transported.2.2.2.2.2.1\n  have phaseAtT := phaseData.1"],
 ["retained_flat_projection","have currentFlat := phaseAtT.2.2.2.1"],
 ["retained_band_projection","have previousBand := earlier.2.2.2.1"],
 ["actual_nine_projection","have currentNine := previousBand.1.1.1"],
 ["correct_NineBand_constructor","refine ⟨hNineEarlier, pNineEarlier, previousBand.1.1, ?_, ?_, ?_, ?_⟩"],
 ["same_Q_cell","have qCell := actual_growing_cell W q (s - 7) aq endQ"],
 ["same_Q_reflected","folded_carry_transition q W (s - 8) (by omega) aq.2.2.2.1"],
 ["Q_shared_substitution","qPreviousValue, qPreviousLow, qPreviousBack] at qCell"],
 ["actual_tau_bound","tauBound,"],
 ["middle_true_parameters","OneTenMiddleAt W P q h p g u v (s - 7) 1 1 (carry b (s - 8))"],
 ["return_true_parameters","OneTenReturnAt W P q h p g u v (s - 6) 1 1 (carry b (s - 8))"],
 ["middle_actual_U_low","rw [nextPrevious, uDeepLow]"],
 ["middle_actual_V_low","exact vDeepLow"],
 ["middle_actual_U_ref","exact uDeepBack"],
 ["retained_return_tau0","simpa [tauZero] using phaseAtT"],
 ["retained_return_tau1","simpa [tauOne] using phaseAtT"],
 ["earlier_Q_domain","have qEarlierValues : q (s - 8) = 1 ∨ q (s - 8) = 10 := by omega"],
 ["earlier_R_cell","actual_ng_cell W r (s - 8) ar endR (by omega)"],
 ["earlier_U_cell","actual_ng_cell W u (s - 8) au endU (by omega)"],
 ["earlier_V_cell","actual_ng_cell W v (s - 8) av endV (by omega)"],
 ["R_actual_outlets","rPreviousLowZero, rPreviousBackOne] at earlierR"],
 ["U_actual_outlets","uPreviousLowOne, uPreviousBackZero] at earlierU"],
 ["V_actual_outlets","vPreviousLow, vPreviousBackZero] at earlierV"]
 ])yes("actual."+id,local.body.includes(fragment));
 for(const f of sup.predicate.outer_fields.slice(1))yes("predicate.supplied."+f.slice(0,100),pred.body.includes(f));
 same("hierarchy.Growing_prefix",usedN("GrowingCoupledNineAt").body.split(" ∧")[0],"CoupledNineAt P h p g i");
 same("hierarchy.Coupled_prefix",usedN("CoupledNineAt").body.split(" ∧")[0],"NineBandAt P g i");
 yes("hierarchy.Flat_NineBand",usedN("FlatNineAt").body.includes("h i = 9 ∧ p i = 9 ∧ NineBandAt P g i"));
 yes("hierarchy.phase_flat",usedN("OneTenPhaseAt").body.startsWith("a ≤ 1 ∧ m ≤ 1 ∧ n ≤ 1 ∧\n  FlatNineAt"));
 yes("hierarchy.twostep_phase",usedN("OneTenTwoStepData").body.startsWith("OneTenPhaseAt"));
 yes("hierarchy.middle_Uout",usedN("OneTenMiddleAt").body.includes("carry u (i + 1) = 1 - a"));
 yes("hierarchy.middle_Vout",usedN("OneTenMiddleAt").body.includes("carry v (i + 1) = 0"));
 yes("hierarchy.return_retains_phase",usedN("OneTenReturnAt").body.includes("OneTenPhaseAt W P q h p g u v i (1 - a)"));
 const symbolic=obj("SYMBOLIC");same("symbolic.source",symbolic.source,api.source);same("symbolic.count",symbolic.equations.length,7);
 const norm=p=>Object.fromEntries(Object.entries(p).filter(([k,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));
 for(const e of symbolic.equations){const total={};for(const p of e.inputs)for(const[k,v]of Object.entries(p))total[k]=(total[k]||0)+v;same("symbolic."+e.name+".expected",norm(total),e.expected);same("symbolic."+e.name+".record",norm(total),e.actual);yes("symbolic."+e.name+".pass",e.pass);}
 const consumers=obj("CONSUMERS");same("consumer.source",consumers.source,api.source);same("consumer.no_traversal",consumers.no_fresh_traversal,true);same("consumer.no_cycle",consumers.no_global_cycle_or_descent_claim,true);
 same("scope.parent_first",scope.whole_R467_first,true);same("scope.original17",scope.original17_binders_literal,true);same("scope.new_premise",scope.new_caller_premise,false);same("scope.new_transport",scope.new_transport,false);same("scope.tau",scope.actual_tau,"carry b (s - 8)");
 const deps=obj("DEPENDENCIES"),pc=obj("PARENT_COMPLETE"),pr=obj("PARENT_RECEIPT");
 same("dependency.parent.source",deps.parent.source,H.ident(req("PARENT_SOURCE")));same("dependency.parent.api",deps.parent.api,H.ident(req("PARENT_API")));
 same("dependency.parent.complete",deps.parent.complete,H.ident(req("PARENT_COMPLETE")));same("dependency.parent.receipt",deps.parent.receipt,H.ident(req("PARENT_RECEIPT")));
 same("dependency.parent.receipt_join",pr.complete,deps.parent.complete);
 same("dependency.parent.members",deps.parent.members.length,pc.members.length);
 for(let n=0;n<pc.members.length;n++){const m=pc.members[n];same("dependency.parent.member."+n,H.ident(m.body),m.identity);same("dependency.parent.join."+n,deps.parent.members[n].identity,m.identity);}
 const cp=obj("R465_PEER_COMPLETE"),dr=obj("R465_PEER_RECEIPT"),dd=obj("R465_PEER_DECISION"),dp=deps.closed_R465_peer;
 same("dependency.R465.complete",dp.complete,H.ident(req("R465_PEER_COMPLETE")));same("dependency.R465.decision",dp.decision,H.ident(req("R465_PEER_DECISION")));same("dependency.R465.receipt",dp.receipt,H.ident(req("R465_PEER_RECEIPT")));
 same("dependency.R465.selected",dd.selected.source,H.ident(req("R465_SOURCE")));same("dependency.R465.receipt_complete",dr.complete,dp.complete);same("dependency.R465.receipt_decision",dr.decision,dp.decision);same("dependency.R465.member_count",dp.members.length,cp.members.length);
 for(let n=0;n<cp.members.length;n++){const m=cp.members[n];same("dependency.R465.member."+n,H.ident(m.body),m.identity);same("dependency.R465.join."+n,dp.members[n].identity,m.identity);same("dependency.R465.role."+n,dp.members[n].role,m.role);}
 for(const d of deps.source_owner_readback)same("dependency.owner."+d.role,d.identity,H.ident(req(d.role)));
 const history=obj("HISTORY");same("history.source",history.source,api.source);same("history.status",history.status,"SOURCE_UNCHANGED_NO_CANDIDATE_CORRECTION");
 const argument=obj("ARGUMENT");same("argument.source",argument.source,api.source);same("argument.symbolic",argument.symbolic_certificate,H.ident(req("SYMBOLIC")));
 const topics=argument.topics;same("topics.count",topics.length,36);
 for(const[k,v]of Object.entries(execution))same("execution."+k,v,0);
 const failures=checks.filter(c=>!c.pass);
 return{schema:"R468_REPRODUCIBLE_SOURCE_REPORT_V1",status:failures.length?"FAILED_SOURCE_DATA_COMPARISONS":"PASS_SOURCE_DATA_ONLY_UNCOMPILED",selection:{source:api.source,public:api.public,full:api.full},counts:{checks:checks.length,passed:checks.length-failures.length,failed:failures.length,own_contracts:9,public_contracts:4,private_contracts:5,imported_contracts:355,total_contracts:364,direct_owner_contracts:ownerCount,direct_owners:manifest.direct_owner_roles.length,inputs:manifest.inputs.length,topics:topics.length,public:[4,72,2],full:[623,7084,358]},topics,checks,failures,execution:{javascript_source_data_check:true,lean:0,native:0,host:0,provider:0,ref:0,enumeration:0},scope};
};
