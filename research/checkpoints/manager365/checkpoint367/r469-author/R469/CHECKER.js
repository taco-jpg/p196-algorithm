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
 same("counts.own",own.length,10);same("counts.used",used.length,364);same("counts.total",own.length+used.length,374);
 same("counts.unique",new Set([...own,...used].map(d=>d.owner+":"+d.qualified)).size,374);
 same("source.identity",api.source,H.ident(source));same("public.identity",api.public,H.ident(req("PUBLIC")));same("full.identity",api.full,H.ident(req("FULL")));
 const fields=["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner"];
 const ownFields=[...fields,"offset","opens"],oldContracts=[...pa.used_contracts,...pa.declarations];
 same("parent.contract_count",oldContracts.length,364);
 for(let n=0;n<oldContracts.length;n++)for(const f of fields)same("parent.contract."+n+"."+f,used[n][f],oldContracts[n][f]);
 for(const d of own){const a=E.apiDecl(source,d.name,H.ident(source).git_blob,d.kind);a.body=clean(a.body);a.declaration=clean(a.declaration);for(const f of ownFields)same("own."+d.name+"."+f,d[f],a[f]);}
 let ownerCount=0;
 for(const role of manifest.direct_owner_roles){
  const body=req(role),sha=H.ident(body).git_blob,ds=used.filter(d=>d.owner===sha);yes("owner.used."+role,ds.length>0);
  for(const d of ds){ownerCount++;const a=E.apiDecl(body,d.name,sha,d.kind);a.body=clean(a.body);a.declaration=clean(a.declaration);for(const f of fields)same("owner."+role+"."+d.name+"."+f,d[f],a[f]);}
 }
 same("owners.files",manifest.direct_owner_roles.length,39);same("owners.contracts",ownerCount,235);
 for(const c of api.copied_private){
  const role=must(manifest.direct_owner_roles,r=>H.ident(req(r)).git_blob===c.donor_owner,"donor owner "+c.name);
  const donor=req(role),a=E.apiDecl(donor,c.name,c.donor_owner);
  same("donor."+c.name+".whole",ownN(c.name).declaration,clean(a.declaration));
  same("donor."+c.name+".record",c.donor_declaration,clean(a.declaration));
  same("donor."+c.name+".selected",c.selected_declaration,ownN(c.name).declaration);
 }
 same("donor.count",api.copied_private.length,6);
 const pb=P.blocks(req("PUBLIC")),fb=P.blocks(req("FULL")),old=P.blocks(req("PARENT_FULL"));
 const tr=fb.filter(b=>b.proof==="exact Iff.rfl"||b.proof==="exact rfl").length,rec=fb.filter(b=>b.proof.startsWith("funext ")).length,con=fb.filter(b=>b.proof.startsWith("constructor")).length;
 same("public.inventory",[pb.length,pb.reduce((n,b)=>n+b.args.length,0),pb.filter(b=>b.proof==="exact Iff.rfl").length],[4,73,2]);
 same("full.inventory",[fb.length,fb.reduce((n,b)=>n+b.args.length,0),tr+rec+con],[627,7157,360]);same("full.body_partition",[tr,rec,con],[354,5,1]);
 same("full.parent_count",old.length,623);same("full.unique",new Set(fb.map(b=>b.query)).size,627);
 for(let n=0;n<old.length;n++){same("parent.audit."+n+".query",fb[n].query,old[n].query);same("parent.audit."+n+".whole",fb[n].block,old[n].block);}
 const publicOwn=own.filter(d=>!d.header.startsWith("private "));
 same("public.source_count",publicOwn.length,4);
 for(let n=0;n<publicOwn.length;n++){const d=publicOwn[n],b=pb[n];same("public."+n+".query",b.query,d.qualified);same("public."+n+".binders",b.binders,d.binders);same("public."+n+".args",b.args,d.args);same("full.addition."+n,fb[623+n].block,b.block);yes("public."+n+".namespace",b.opens.includes(d.namespace));}
 const gen=Function(req("GENERATOR"))()(I);same("generator.public",gen.public,req("PUBLIC"));same("generator.full",gen.full,req("FULL"));
 const inv=obj("INVERSE");
 same("inverse.source",inv.source.operations[0].text,source);same("inverse.source.empty",source.replace(inv.source.inverse[0].text,""),"");
 same("inverse.public",inv.public_audit.operations[0].text,req("PUBLIC"));same("inverse.public.empty",req("PUBLIC").replace(inv.public_audit.inverse[0].text,""),"");
 let forward=req("PARENT_FULL");for(const op of inv.full_audit.operations){if(op.op==="replace_prefix"){yes("inverse.forward.prefix",forward.startsWith(op.before));forward=op.after+forward.slice(op.before.length);}else if(op.op==="append_exact")forward+=op.text;else throw Error("Unknown forward op");}same("inverse.forward.full",forward,req("FULL"));
 let backward=req("FULL");for(const op of inv.full_audit.inverse){if(op.op==="remove_suffix_exact"){yes("inverse.backward.suffix",backward.endsWith(op.text));backward=backward.slice(0,-op.text.length);}else if(op.op==="replace_prefix"){yes("inverse.backward.prefix",backward.startsWith(op.before));backward=op.after+backward.slice(op.before.length);}else throw Error("Unknown inverse op");}same("inverse.backward.full",backward,req("PARENT_FULL"));

 const pred=ownN("EighteenPriorEightOneEarlierBandAt"),local=ownN("actual_prior_eight_one_earlier_band"),data=ownN("SeventeenHighEighteenPriorEightOneEarlierBandData"),endpoint=ownN("seventeen_high_eighteen_prior_eight_one_earlier_band");
 const parentPred=usedN("EighteenPriorEightOneEarlierMiddleAt"),parentData=usedN("SeventeenHighEighteenPriorEightOneEarlierMiddleData"),parentEnd=usedN("seventeen_high_eighteen_prior_eight_one_earlier_middle");
 const wholeArgs="L W P J a r u v q h p g b c e f";
 same("Original17.binders",endpoint.binders,parentEnd.binders);same("Original17.args",endpoint.args,parentEnd.args);same("Original17.arity",endpoint.arity,17);
 same("pointwise.arity",local.arity,21);
 yes("Original17.whole_parent_first",endpoint.type.startsWith("("+parentEnd.type+") ∧"));
 same("endpoint.quantified_scope",data.body,parentData.body.replaceAll("EighteenPriorEightOneEarlierMiddleAt","EighteenPriorEightOneEarlierBandAt"));
 yes("endpoint.one_parent",endpoint.body.includes("have retained := seventeen_high_eighteen_prior_eight_one_earlier_middle\n    "+wholeArgs+" old"));
 yes("endpoint.complete_retained",endpoint.body.includes("refine ⟨retained, ?_⟩"));
 for(const fragment of [
  "intro k hk exited before i data","supplied.2 count positive bounded walk eighteen",
  "intro regularNine uOutZero vOutOne nextVFourteen kappa",
  "precursorSupply regularNine uOutZero vOutOne nextVFourteen kappa",
  "intro bHigh aFirst bFirst aLast cLow","priorSupply bHigh aFirst bFirst aLast cLow",
  "intro eightValue","intro qTen hNine","earlier.2 qTen hNine",
  "have originalBefore : ∀ n, 3 ≤ n → n < 3 + k →",
  "have chosen := before (n - 3) (by omega)",
  "have sameIndex : 3 + (n - 3) = n := by omega",
  "simpa only [sameIndex] using chosen",
  "i (i + 2 * count) (3 + k) sameCuts originalBefore"
 ])yes("endpoint.literal."+fragment,endpoint.body.includes(fragment));
 const sup=obj("SUPPLY"),scope=sup.scope,execution=sup.execution;
 same("supply.source",sup.source,api.source);same("supply.original17.binders",sup.original17.binders,endpoint.binders);same("supply.original17.args",sup.original17.args,endpoint.args);
 same("supply.original17.old_type",sup.original17.whole_parent_type,parentEnd.type);same("supply.original17.selected_type",sup.original17.selected_type,endpoint.type);
 same("supply.pointwise.header",sup.pointwise_history.header,local.header);
 yes("supply.pointwise.explicit_before",local.binders.includes(sup.pointwise_history.additional_binder));
 same("supply.pointwise.original17_unchanged",sup.pointwise_history.not_an_extra_original17_input,true);
 same("supply.predicate.body",sup.predicate.whole_body,pred.body);
 same("supply.predicate.assembled",sup.predicate.outer_fields.join(" ∧\n  "),pred.body);
 same("supply.predicate.fields",sup.predicate.outer_fields.length,8);
 same("supply.predicate.first",sup.predicate.outer_fields[0],parentPred.name+" "+wholeArgs+" i s j");
 same("supply.predicate.quantified_history",sup.predicate.outer_fields[1],"(∀ n, 3 ≤ n → n < j → GrowingCoupledNineAt W P q h p g n)");
 same("supply.proof_fields.length",sup.predicate.proof_construction.retained_fields.length,7);
 yes("supply.proof_fields.actual",local.body.includes("refine ⟨"+sup.predicate.proof_construction.retained_fields.join(", ")+", ?_⟩"));
 yes("supply.proof_final_case",local.body.includes("rcases hModes with one | four | nine"));
 same("supply.quantified.whole",sup.quantified_endpoint.whole_body,data.body);
 for(const c of sup.owner_contracts){const u=usedN(c.name);for(const f of ["name","qualified","owner","header","type","body"])same("supply.owner."+c.name+"."+f,c[f],u[f]);}
 same("supply.tau",sup.actual_notation.tau,"carry b(s-8)");
 const before=(id,a,b)=>yes("order."+id,local.body.indexOf(a)>=0&&local.body.indexOf(a)<local.body.indexOf(b));
 before("room_before_physical","have room : s + 1 < L","have cells := physical_cells");
 before("room_before_H_cell","have room : s + 1 < L","have hc := actual_ng_cell");
 before("room_before_Q_cell","have room : s + 1 < L","have hereQ := actual_growing_cell");
 before("band_before_H_modes","have currentBand :","have hModes :");
 before("original_same_exit_before_band","have sameExit : j = s + 1","have currentBand :");
 before("Q1_core_before_notOne","have oneCore :","have notOne :");
 before("prior_H12_before_Q_aliases","have requiredH : h (s - 9) = 12","have priorQValues :");
 before("prior_aliases_before_Q_previous","have priorQValues :","have precedingQ :=");
 before("earliest_reflection_before_H_upper","have earliestBack := earliestCuts.2","have upperH :");
 before("H1_exclusion_before_final","have notOne :","refine ⟨saved, before, previousBand");
 for(const [id,fragment]of [
 ["retained_current_flat","rcases old with ⟨deltaData, nextFlat, _middle, _sameReturn,"],
 ["retained_intrinsic_thirteen","rcases deltaData with ⟨rhoData,\n    thirteen,"],
 ["retained_system","have system := precursor.1"],
 ["retained_same_exit","have sameExit : j = s + 1 := transported.2.2.2.2.1"],
 ["actual_current_band","before (s - 8) (by omega) (by omega)"],
 ["actual_previous_band","before (s - 9) (by omega) (by omega)"],
 ["current_nine_projection","have currentNine := currentBand.1.1.1"],
 ["previous_nine_projection","have previousNine := previousBand.1.1.1"],
 ["correct_Flat_NineBand","refine ⟨nine, pNine, currentBand.1.1, ?_, ?_, ?_, ?_⟩"],
 ["complete_cells","have cells := physical_cells W P q h p g u v (s - 8)\n    savedCtx au av endU endV mapU mapV (by omega) (by omega)"],
 ["H_actual_outlets","currentNext, hNextIn, hNextInner] at hc"],
 ["P_actual_outlets","currentNine, currentNext, pNextIn, pNextInner] at pc"],
 ["H_three_values","have hModes : h (s - 8) = 1 ∨ h (s - 8) = 4 ∨ h (s - 8) = 9 := by omega"],
 ["Q1_absolute_corridor","exact before (3 + n) (by omega) (by omega)"],
 ["Q1_current_identity","have atCurrent : 4 + (s - 12) = s - 8 := by omega"],
 ["Q1_next_identity","have atNext : 5 + (s - 12) = s - 7 := by omega"],
 ["Q1_retained_flat","simpa only [atNext] using nextFlat"],
 ["Q1_exact_supplier","W P q h p g (j - 3) (s - 12) corridor (by omega) oneAt flatAt"],
 ["Q1_all_modes","rcases supplied with ⟨_band, _qOne, _hl, _hb, _pl, _pb, four | nine⟩"],
 ["H1_current_H_low","have hOneLow : carry h (s - 8) = 1 := by omega"],
 ["H1_current_H_ref","have hOneBack : carry h (P - (s - 8)) = 0 := by omega"],
 ["H1_current_P_low","have pOneLow : carry p (s - 8) = 0 := by omega"],
 ["H1_current_P_ref","have pOneBack : carry p (P - (s - 8)) = 0 := by omega"],
 ["same_preceding_H","actual_ng_cell P h (s - 9) ah endH (by omega)"],
 ["same_preceding_P","actual_ng_cell P p (s - 9) ap endP (by omega)"],
 ["H_prior_twelve","have requiredH : h (s - 9) = 12 := by omega"],
 ["same_current_Q","actual_growing_cell W q (s - 8) aq endQ"],
 ["Q_current_substitution","qLowAtNext, qBackAtCurrent, ten, hOne] at hereQ"],
 ["Q_same_previous_reflection","folded_carry_transition q W (s - 9) (by omega) aq.2.2.2.1"],
 ["Q_true_previous_cap","have priorQCap := aq.2.2.1 (s - 9) (by omega)"],
 ["Q_both_aliases","have priorQValues : q (s - 9) = 0 ∨ q (s - 9) = 9 := by omega"],
 ["Q_same_preceding_cell","actual_growing_cell W q (s - 9) aq endQ"],
 ["Q_true_earliest_reflection","folded_carry_transition q W (s - 10) (by omega) aq.2.2.2.1"],
 ["Q_prior_alias_split","rcases priorQValues with zero | nine"],
 ["Q_preceding_H_upper","have upperH : h (s - 9) ≤ 10 := by"],
 ["H4_true_state","have state : H4NineAt W P q h p g u v (s - 8) 1 4 9 0 1 0 1 := by"],
 ["H4_complete_constructor","refine ⟨currentBand, cells, four, pNine, qValues, qLow, qBackAtCurrent, ?_, ?_, ?_, ?_⟩"],
 ["phase_only_guarded","intro ten\n    rcases earlierTen ten with"],
 ["phase_actual_parameters","refine ⟨by decide, by decide, tauBound, flatAt, currentBand,"],
 ["phase_actual_UV","uLow, vLow, uBack, vBack, ?_, ?_, ten,"],
 ["phase_actual_U_out","simpa only [currentNext] using uPreviousLowOne"],
 ["phase_actual_U_ref_out","simpa only [currentNext] using uPreviousBackZero"],
 ["phase_actual_V_out","simpa only [currentNext] using vPreviousLow"],
 ["phase_actual_V_ref_out","simpa only [currentNext] using vPreviousBackZero"]
 ])yes("actual."+id,local.body.includes(fragment));
 same("Q1.one_supplier_call",(local.body.match(/\bearlier_q_one_from_before_flat\b/g)||[]).length,1);
 same("core.owner",inv.core_supplier.owner,usedN("earlier_q_one_from_before_flat").owner);
 same("core.arity",usedN("earlier_q_one_from_before_flat").arity,12);
 same("hierarchy.Growing_prefix",usedN("GrowingCoupledNineAt").body.split(" ∧")[0],"CoupledNineAt P h p g i");
 same("hierarchy.Coupled_prefix",usedN("CoupledNineAt").body.split(" ∧")[0],"NineBandAt P g i");
 yes("hierarchy.Flat_NineBand",usedN("FlatNineAt").body.includes("h i = 9 ∧ p i = 9 ∧ NineBandAt P g i"));
 yes("hierarchy.phase_flat",usedN("OneTenPhaseAt").body.startsWith("a ≤ 1 ∧ m ≤ 1 ∧ n ≤ 1 ∧\n  FlatNineAt"));
 yes("hierarchy.H4_trueUV",ownN("physical_cells").body.includes("true_uv_at W u v q i hu hv cu cv uv vq room"));
 yes("hierarchy.Q1_full_record",usedN("HighNineU11EarlierQOneAt").body.includes("FlatNineAt P h p g w"));
 const masked=R.maskLeanPreservingLength(source);
 yes("source.no_proof_escape",!/\b(?:sorry|admit|axiom|native_decide|unsafe|by_contra)\b|Nat\.find/.test(masked));
 yes("source.no_new_transport",!/\b(?:one_ten_to_existing_exit|high_direct_flat_to_existing_exit|reversed_h_to_existing_exit)\b/.test(local.body));
 yes("source.no_new_actual_witness",!/obtain.*Canonical|canonical_unique|Classical\.choose/.test(local.body));
 const history=obj("HISTORY"),headerResults=[];
 for(const [role,text]of [["SOURCE",source],["PUBLIC",req("PUBLIC")],["FULL",req("FULL")]]){
  yes("options."+role+".autoImplicit",text.includes("set_option autoImplicit false"));
  yes("options."+role+".async",text.includes("set_option Elab.async false"));
  const lines=R.maskLeanPreservingLength(text).split("\n"),imports=[],late=[];let first=null;
  for(let n=0;n<lines.length;n++){const line=lines[n].trim();if(!line)continue;if(/^import\b/.test(line)){imports.push(n+1);if(first!==null)late.push(n+1);}else if(first===null)first=n+1;}
  const result={role,identity:H.ident(text),imports:imports.length,last_import_line:imports.at(-1),first_non_import_command_line:first,single_leading_header:imports.length>0&&late.length===0,late_imports:late};
  headerResults.push(result);yes("header."+role+".single_leading_import_block",result.single_leading_header);
 }
 same("header.record",headerResults,history.audit_header_checks);
 const symbolic=obj("SYMBOLIC");same("symbolic.source",symbolic.source,api.source);same("symbolic.count",symbolic.equations.length,6);
 const norm=p=>Object.fromEntries(Object.entries(p).filter(([k,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));
 for(const e of symbolic.equations){const total={};for(const p of e.inputs)for(const[k,v]of Object.entries(p))total[k]=(total[k]||0)+v;same("symbolic."+e.name+".expected",norm(total),e.expected);same("symbolic."+e.name+".record",norm(total),e.actual);yes("symbolic."+e.name+".pass",e.pass);}
 const consumers=obj("CONSUMERS");same("consumer.source",consumers.source,api.source);same("consumer.no_traversal",consumers.no_fresh_traversal,true);same("consumer.no_cycle",consumers.no_global_cycle_or_descent_claim,true);
 same("scope.parent_first",scope.whole_R468_first,true);same("scope.original17",scope.original17_binders_literal,true);same("scope.new_premise",scope.new_original17_caller_premise,false);same("scope.new_transport",scope.new_transport,false);same("scope.tau",scope.actual_tau,"carry b (s - 8)");
 const deps=obj("DEPENDENCIES"),pc=obj("PARENT_COMPLETE"),pr=obj("PARENT_RECEIPT");
 same("dependency.parent.source",deps.parent.source,H.ident(req("PARENT_SOURCE")));same("dependency.parent.api",deps.parent.api,H.ident(req("PARENT_API")));
 same("dependency.parent.complete",deps.parent.complete,H.ident(req("PARENT_COMPLETE")));same("dependency.parent.receipt",deps.parent.receipt,H.ident(req("PARENT_RECEIPT")));
 same("dependency.parent.receipt_join",pr.complete,deps.parent.complete);
 same("dependency.parent.members",deps.parent.members.length,pc.members.length);
 for(let n=0;n<pc.members.length;n++){const m=pc.members[n];same("dependency.parent.member."+n,H.ident(m.body),m.identity);same("dependency.parent.join."+n,deps.parent.members[n].identity,m.identity);}
 const cp=obj("R466_PEER_COMPLETE"),dr=obj("R466_PEER_RECEIPT"),dd=obj("R466_PEER_DECISION"),dp=deps.closed_R466_peer;
 same("dependency.R466.complete",dp.complete,H.ident(req("R466_PEER_COMPLETE")));same("dependency.R466.decision",dp.decision,H.ident(req("R466_PEER_DECISION")));same("dependency.R466.receipt",dp.receipt,H.ident(req("R466_PEER_RECEIPT")));
 same("dependency.R466.selected",dd.selected.source,H.ident(req("R466_SOURCE")));same("dependency.R466.receipt_complete",dr.complete,dp.complete);same("dependency.R466.receipt_decision",dr.decision,dp.decision);same("dependency.R466.member_count",dp.members.length,cp.members.length);
 for(let n=0;n<cp.members.length;n++){const m=cp.members[n];same("dependency.R466.member."+n,H.ident(m.body),m.identity);same("dependency.R466.join."+n,dp.members[n].identity,m.identity);same("dependency.R466.role."+n,dp.members[n].role,m.role);}
 for(const d of deps.source_owner_readback)same("dependency.owner."+d.role,d.identity,H.ident(req(d.role)));
 same("history.source",history.source,api.source);same("history.status",history.status,"SOURCE_UNCHANGED_NO_CANDIDATE_CORRECTION");
 const argument=obj("ARGUMENT");same("argument.source",argument.source,api.source);same("argument.symbolic",argument.symbolic_certificate,H.ident(req("SYMBOLIC")));
 const topics=argument.topics;same("topics.count",topics.length,40);
 for(const[k,v]of Object.entries(execution))same("execution."+k,v,0);
 const failures=checks.filter(c=>!c.pass);
 return{schema:"R469_REPRODUCIBLE_SOURCE_REPORT_V1",status:failures.length?"FAILED_SOURCE_DATA_COMPARISONS":"PASS_SOURCE_DATA_ONLY_UNCOMPILED",selection:{source:api.source,public:api.public,full:api.full},counts:{checks:checks.length,passed:checks.length-failures.length,failed:failures.length,own_contracts:10,public_contracts:4,private_contracts:6,imported_contracts:364,total_contracts:374,direct_owner_contracts:ownerCount,direct_owners:manifest.direct_owner_roles.length,inputs:manifest.inputs.length,topics:topics.length,public:[4,73,2],full:[627,7157,360]},topics,checks,failures,execution:{javascript_source_data_check:true,lean:0,native:0,host:0,provider:0,ref:0,enumeration:0},scope};
};
