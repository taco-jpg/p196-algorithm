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
 same("counts.own",own.length,9);same("counts.used",used.length,374);same("counts.total",own.length+used.length,383);
 same("counts.unique",new Set([...own,...used].map(d=>d.owner+":"+d.qualified)).size,383);
 same("source.identity",api.source,H.ident(source));same("public.identity",api.public,H.ident(req("PUBLIC")));same("full.identity",api.full,H.ident(req("FULL")));
 const fields=["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner"];
 const ownFields=[...fields,"offset","opens"],oldContracts=[...pa.used_contracts,...pa.declarations];
 same("parent.contract_count",oldContracts.length,374);
 for(let n=0;n<oldContracts.length;n++)for(const f of fields)same("parent.contract."+n+"."+f,used[n][f],oldContracts[n][f]);
 for(const d of own){const a=E.apiDecl(source,d.name,H.ident(source).git_blob,d.kind);a.body=clean(a.body);a.declaration=clean(a.declaration);for(const f of ownFields)same("own."+d.name+"."+f,d[f],a[f]);}
 let ownerCount=0;
 for(const role of manifest.direct_owner_roles){
  const body=req(role),sha=H.ident(body).git_blob,ds=used.filter(d=>d.owner===sha);yes("owner.used."+role,ds.length>0);
  for(const d of ds){ownerCount++;const a=E.apiDecl(body,d.name,sha,d.kind);a.body=clean(a.body);a.declaration=clean(a.declaration);for(const f of fields)same("owner."+role+"."+d.name+"."+f,d[f],a[f]);}
 }
 same("owners.files",manifest.direct_owner_roles.length,40);same("owners.contracts",ownerCount,245);
 for(const c of api.copied_private){
  const role=must(manifest.direct_owner_roles,r=>H.ident(req(r)).git_blob===c.donor_owner,"donor owner "+c.name);
  const donor=req(role),a=E.apiDecl(donor,c.name,c.donor_owner);
  same("donor."+c.name+".whole",ownN(c.name).declaration,clean(a.declaration));
  same("donor."+c.name+".record",c.donor_declaration,clean(a.declaration));
  same("donor."+c.name+".selected",c.selected_declaration,ownN(c.name).declaration);
 }
 same("donor.count",api.copied_private.length,5);
 const pb=P.blocks(req("PUBLIC")),fb=P.blocks(req("FULL")),old=P.blocks(req("PARENT_FULL"));
 const tr=fb.filter(b=>b.proof==="exact Iff.rfl"||b.proof==="exact rfl").length,rec=fb.filter(b=>b.proof.startsWith("funext ")).length,con=fb.filter(b=>b.proof.startsWith("constructor")).length;
 same("public.inventory",[pb.length,pb.reduce((n,b)=>n+b.args.length,0),pb.filter(b=>b.proof==="exact Iff.rfl").length],[4,72,2]);
 same("full.inventory",[fb.length,fb.reduce((n,b)=>n+b.args.length,0),tr+rec+con],[631,7229,362]);same("full.body_partition",[tr,rec,con],[356,5,1]);
 same("full.parent_count",old.length,627);same("full.unique",new Set(fb.map(b=>b.query)).size,631);
 for(let n=0;n<old.length;n++){same("parent.audit."+n+".query",fb[n].query,old[n].query);same("parent.audit."+n+".whole",fb[n].block,old[n].block);}
 const publicOwn=own.filter(d=>!d.header.startsWith("private "));
 same("public.source_count",publicOwn.length,4);
 for(let n=0;n<publicOwn.length;n++){const d=publicOwn[n],b=pb[n];same("public."+n+".query",b.query,d.qualified);same("public."+n+".binders",b.binders,d.binders);same("public."+n+".args",b.args,d.args);same("full.addition."+n,fb[627+n].block,b.block);yes("public."+n+".namespace",b.opens.includes(d.namespace));}
 const gen=Function(req("GENERATOR"))()(I);same("generator.public",gen.public,req("PUBLIC"));same("generator.full",gen.full,req("FULL"));
 const inv=obj("INVERSE");
 same("inverse.source",inv.source.operations[0].text,source);same("inverse.source.empty",source.replace(inv.source.inverse[0].text,""),"");
 same("inverse.public",inv.public_audit.operations[0].text,req("PUBLIC"));same("inverse.public.empty",req("PUBLIC").replace(inv.public_audit.inverse[0].text,""),"");
 let forward=req("PARENT_FULL");for(const op of inv.full_audit.operations){if(op.op==="replace_prefix"){yes("inverse.forward.prefix",forward.startsWith(op.before));forward=op.after+forward.slice(op.before.length);}else if(op.op==="append_exact")forward+=op.text;else throw Error("Unknown forward op");}same("inverse.forward.full",forward,req("FULL"));
 let backward=req("FULL");for(const op of inv.full_audit.inverse){if(op.op==="remove_suffix_exact"){yes("inverse.backward.suffix",backward.endsWith(op.text));backward=backward.slice(0,-op.text.length);}else if(op.op==="replace_prefix"){yes("inverse.backward.prefix",backward.startsWith(op.before));backward=op.after+backward.slice(op.before.length);}else throw Error("Unknown inverse op");}same("inverse.backward.full",backward,req("PARENT_FULL"));

 const pred=ownN("EighteenPriorEightOneTauTenAt"),local=ownN("actual_prior_eight_one_tau_ten"),data=ownN("SeventeenHighEighteenPriorEightOneTauTenData"),endpoint=ownN("seventeen_high_eighteen_prior_eight_one_tau_ten");
 const parentPred=usedN("EighteenPriorEightOneEarlierBandAt"),parentData=usedN("SeventeenHighEighteenPriorEightOneEarlierBandData"),parentEnd=usedN("seventeen_high_eighteen_prior_eight_one_earlier_band");
 const wholeArgs="L W P J a r u v q h p g b c e f";
 same("Original17.binders",endpoint.binders,parentEnd.binders);same("Original17.args",endpoint.args,parentEnd.args);same("Original17.arity",endpoint.arity,17);
 same("pointwise.arity",local.arity,20);
 yes("Original17.whole_parent_first",endpoint.type.startsWith("("+parentEnd.type+") ∧"));
 same("endpoint.quantified_scope",data.body,parentData.body.replaceAll("EighteenPriorEightOneEarlierBandAt","EighteenPriorEightOneTauTenAt"));
 yes("endpoint.one_parent",endpoint.body.includes("have retained := seventeen_high_eighteen_prior_eight_one_earlier_band\n    "+wholeArgs+" old"));
 yes("endpoint.complete_retained",endpoint.body.includes("refine ⟨retained, ?_⟩"));
 for(const fragment of [
  "intro k hk exited before i data","supplied.2 count positive bounded walk eighteen",
  "intro regularNine uOutZero vOutOne nextVFourteen kappa",
  "precursorSupply regularNine uOutZero vOutOne nextVFourteen kappa",
  "intro bHigh aFirst bFirst aLast cLow","priorSupply bHigh aFirst bFirst aLast cLow",
  "intro eightValue","intro qTen hNine","earlier.2 qTen hNine",
  "i (i + 2 * count) (3 + k) sameCuts"
 ])yes("endpoint.literal."+fragment,endpoint.body.includes(fragment));
 const sup=obj("SUPPLY"),scope=sup.scope,execution=sup.execution;
 same("supply.source",sup.source,api.source);same("supply.original17.binders",sup.original17.binders,endpoint.binders);same("supply.original17.args",sup.original17.args,endpoint.args);
 same("supply.original17.old_type",sup.original17.whole_parent_type,parentEnd.type);same("supply.original17.selected_type",sup.original17.selected_type,endpoint.type);
 same("supply.pointwise.header",sup.pointwise_history.header,local.header);same("supply.pointwise.arity",sup.pointwise_history.arity,20);same("supply.pointwise.no_new_premise",sup.pointwise_history.additional_caller_premise,false);
 same("supply.predicate.body",sup.predicate.whole_body,pred.body);
 same("supply.predicate.assembled",sup.predicate.outer_fields.join(" ∧\n  "),pred.body);
 same("supply.predicate.fields",sup.predicate.outer_fields.length,3);
 same("supply.predicate.first",sup.predicate.outer_fields[0],parentPred.name+" "+wholeArgs+" i s j");
 same("supply.proof_fields.length",sup.predicate.proof_fields.length,3);
 yes("supply.proof_fields.actual",local.body.endsWith("exact ⟨"+sup.predicate.proof_fields.join(", ")+"⟩"));
 same("supply.quantified.whole",sup.quantified_endpoint.whole_body,data.body);
 for(const c of sup.owner_contracts){const u=usedN(c.name);for(const f of ["name","qualified","owner","header","type","body"])same("supply.owner."+c.name+"."+f,c[f],u[f]);}
 same("supply.tau",sup.actual_notation.tau,"carry b(s-8)");
 const delta=usedN("EighteenPriorEightOneDeltaOneAt"),residual=usedN("EighteenPriorEightOneResidualAt"),zero=usedN("EighteenPriorEightOneZeroLambdaAt"),middle=usedN("EighteenPriorEightOneEarlierMiddleAt");
 same("supply.ECB.owner",sup.exact_ECB_supply.defining_owner,delta.owner);
 for(const f of [...sup.exact_ECB_supply.E_at_y,...sup.exact_ECB_supply.C_at_y,...sup.exact_ECB_supply.B_at_y.slice(1)])yes("supply.actual_ECB."+f,delta.body.includes(f));
 same("supply.E.map_owner",sup.exact_ECB_supply.maps.E.owner,usedN("EightSevenOuterIncoming").owner);
 same("supply.C.map_owner",sup.exact_ECB_supply.maps.C.owner,usedN("EightSevenSecondIncoming").owner);
 same("supply.B.map_owner",sup.exact_ECB_supply.maps.B.owner,usedN("EightAcceptedIncoming").owner);
 same("supply.A.conditional_owner",sup.exact_A_lower_supply.inherited_A_next_ordinary.conditional_owner,residual.owner);
 same("supply.A.lambda_owner",sup.exact_A_lower_supply.inherited_A_next_ordinary.lambda_owner,zero.owner);
 yes("supply.A.conditional_exact",residual.body.includes("(carry a (s - 6) = 0 → carry a (s - 7) = 0)"));
 yes("supply.A.lambda_exact",zero.body.includes("carry a (s - 6) = 0"));
 yes("supply.A.conditional_application",local.body.includes("aPreviousLowZero lambdaZero"));
 same("supply.upper.parent_owner",sup.exact_forward_upper_supply.actual_y_from_R468.owner,middle.owner);
 for(const f of ["carry r (s - 8) = 1 - carry b (s - 8)","carry r (W - (s - 8)) = 0","carry u (s - 8) = 1","carry u (W - (s - 8)) = 1","carry v (s - 8) = 0","carry v (W - (s - 8)) = carry b (s - 8)"])yes("supply.RUV.actual."+f,middle.body.includes(f));
 yes("supply.parent_H4",parentPred.body.includes("H4NineAt W P q h p g u v (s - 8) 1 4 9 0 1 0 1"));
 yes("supply.parent_flat",parentPred.body.includes("FlatNineAt P h p g (s - 8)"));
 const before=(id,a,b)=>yes("order."+id,local.body.indexOf(a)>=0&&local.body.indexOf(a)<local.body.indexOf(b));
 before("room_before_first_map","have room : s + 1 < L","have currentA := actual_growing_cell");
 before("room_before_earlier_B","have room : s + 1 < L","have earlierB := actual_ng_cell");
 before("current_A_before_alternatives","have currentA := actual_growing_cell","have aValues :");
 before("actual_ECB_before_A_upper","have priorB := actual_ng_cell","have aUpper :");
 before("A_upper_before_A_six","have aUpper :","have aSix :");
 before("B_cuts_before_B_previous","have bBackOne :","have earlierB := actual_ng_cell");
 before("B_previous_before_A_positive","have earlierB := actual_ng_cell","have aPositive :");
 before("A_previous_reflection_before_R_lower","have earlierABack := earlierACuts.2","have rLower :");
 before("same_A_cell_before_R_lower","have precedingA := actual_growing_cell","have rLower :");
 before("Q_reflection_before_domain","have priorQBack := priorQCuts.2","have qPreviousValues :");
 before("RUV_before_V_upper","have precedingV := actual_ng_cell","have vUpper :");
 before("V_upper_before_U_upper","have vUpper :","have uUpper :");
 before("U_upper_before_R_upper","have uUpper :","have rUpper :");
 for(const[id,fragment]of [
 ["whole_R469_extraction","rcases old with ⟨middleData, _before, _previousBand, _currentBand,"],
 ["whole_R468_extraction","rcases middleData with ⟨deltaData, nextFlat, _middle, _sameReturn,"],
 ["intrinsic_thirteen","rcases deltaData with ⟨rhoData,\n    thirteen,"],
 ["same_system","have system := precursor.1"],
 ["same_older_B","have earlyB := joint.1.1.2.1"],
 ["same_older_C","have earlyC := joint.1.2.1"],
 ["same_outer_EF","af, endF, mapF, _f0, _f1, _f2, fThree⟩"],
 ["joint_guard","have excluded : carry b (s - 8) = 1 → q (s - 8) = 10 → False := by"],
 ["joint_actual_intro","intro tauOne qTenHere"],
 ["parent_RUV_supplier","rcases earlierTen qTenHere with"],
 ["actual_r_eight","have rEight : r (s - 8) = 8 := by omega"],
 ["actual_a_two","have aTwo : a (s - 8) = 2 := by omega"],
 ["A_y_cell","actual_growing_cell L a (s - 8) aa endA"],
 ["A_y_shared_substitution","rEight, aTwo, aNextLow, aOldestBackZero] at currentA"],
 ["A_x_reflection","folded_carry_transition a L (s - 9) (by omega) aa.2.2.2.1"],
 ["A_x_reflection_substitution","rw [precedingNext, aRefCurrent, aOldestBackZero] at priorACuts"],
 ["A_x_actual_cap","have aPriorCap := aa.2.2.1 (s - 9) (by omega)"],
 ["A_x_actual_bit","have aPriorLowBound := ca (s - 9) (by omega)"],
 ["A_actual_domain","have aValues : a (s - 9) = 6 ∨ a (s - 9) = 15 := by omega"],
 ["E_x_cell","actual_ng_cell L e (s - 9) ae endE (by omega)"],
 ["E_x_actual_outlets","eOldestLowOne, eOldestBackZero] at priorE"],
 ["C_x_cell","actual_ng_cell L c (s - 9) ac endC (by omega)"],
 ["C_x_actual_outlets","cOldestLowOne, cOldestBackOne] at priorC"],
 ["B_x_cell","actual_ng_cell L b (s - 9) ab endB (by omega)"],
 ["B_x_actual_outlets","tauOne, bOldestBackZero] at priorB"],
 ["A_joint_upper","have aUpper : a (s - 9) ≤ 13 := by omega"],
 ["A_six","have aSix : a (s - 9) = 6 := by omega"],
 ["B_thirteen","have bThirteen : b (s - 9) = 13 := by omega"],
 ["B_x_low_zero","have bLowZero : carry b (s - 9) = 0 := by omega"],
 ["B_x_back_one","have bBackOne : carry b (L - (s - 9)) = 1 := by omega"],
 ["B_previous_cell","actual_ng_cell L b (s - 10) ab endB (by omega)"],
 ["B_previous_actual_outlets","rw [mapB (s - 10) (by omega), earlierNext, bLowZero, bBackOne] at earlierB"],
 ["A_previous_positive","have aPositive : 1 ≤ a (s - 10) := by omega"],
 ["A_previous_reflection","folded_carry_transition a L (s - 10) (by omega) aa.2.2.2.1"],
 ["A_previous_shared_reflection","rw [earlierNext, aRefPrevious, aBackAtPrevious] at earlierACuts"],
 ["A_previous_actual_cap","have aEarlierCap := aa.2.2.1 (s - 10) (by omega)"],
 ["A_previous_actual_bit","have aEarlierLowBound := ca (s - 10) (by omega)"],
 ["A_x_growing_cell","actual_growing_cell L a (s - 9) aa endA"],
 ["A_x_true_shift","rw [mapA (s - 9) (by omega), precedingNext, precedingPrevious,"],
 ["A_x_actual_outlets","aSix, aLowAtCurrent, aBackAtPrevious] at precedingA"],
 ["R_lower_seven","have rLower : 7 ≤ r (s - 9) := by omega"],
 ["H_parent_cases","have hValues : h (s - 8) = 4 ∨ h (s - 8) = 9 := by"],
 ["H4_full_projection","exact Or.inl four.1.2.2.1"],
 ["Flat_full_projection","exact Or.inr nine.1.1"],
 ["Q_y_cell","actual_growing_cell W q (s - 8) aq endQ"],
 ["Q_y_actual_outlets","qLowAtNext, qBackAtCurrent, qTenHere] at currentQ"],
 ["Q_x_reflection","folded_carry_transition q W (s - 9) (by omega) aq.2.2.2.1"],
 ["Q_x_actual_reflection","rw [precedingNext, qRefCurrent, qBackAtCurrent, qTenHere] at priorQCuts"],
 ["Q_complete_domain","q (s - 9) = 3 ∨ q (s - 9) = 8 ∨\n        q (s - 9) = 12 ∨ q (s - 9) = 17"],
 ["R_x_cell","actual_ng_cell W r (s - 9) ar endR (by omega)"],
 ["R_x_outlets","rw [mapR (s - 9) (by omega), precedingNext, rLowZero, rBackHere] at precedingR"],
 ["U_x_cell","actual_ng_cell W u (s - 9) au endU (by omega)"],
 ["U_x_outlets","rw [mapU (s - 9) (by omega), precedingNext, uLowHere, uBackHere] at precedingU"],
 ["V_x_cell","actual_ng_cell W v (s - 9) av endV (by omega)"],
 ["V_x_outlets","rw [mapV (s - 9) (by omega), precedingNext, vLowHere, vBackOne] at precedingV"],
 ["V_x_upper","have vUpper : v (s - 9) ≤ 8 := by"],
 ["Q_domain_all_cases","rcases qPreviousValues with three | eight | twelveHere | seventeen"],
 ["U_x_upper","have uUpper : u (s - 9) ≤ 13 := by omega"],
 ["R_x_upper","have rUpper : r (s - 9) ≤ 6 := by omega"],
 ["Q10_forces_tau0","have tenTauZero : q (s - 8) = 10 → carry b (s - 8) = 0 := by"],
 ["tau1_forces_Q1","have tauOneQOne : carry b (s - 8) = 1 → q (s - 8) = 1 := by"],
 ["no_tau_choice","by_cases one : carry b (s - 8) = 1"]
 ])yes("actual."+id,local.body.includes(fragment));
 for(const fragment of [
 "have aRefCurrent : L - 1 - (s - 9) = L - (s - 8) := by omega",
 "have aRefPrevious : L - 1 - (s - 10) = L - (s - 9) := by omega",
 "have qRefCurrent : W - 1 - (s - 9) = W - (s - 8) := by omega",
 "have precedingPrevious : (s - 9) - 1 = s - 10 := by omega"
 ])yes("reflected.actual."+fragment,local.body.includes(fragment));
 yes("H4.definition_field_order",usedN("H4NineAt").body.startsWith("GrowingCoupledNineAt W P q h p g i ∧ H4CellsAt W P q h p g u v i ∧\n  h i = hValue"));
 yes("Flat.definition_field_order",usedN("FlatNineAt").body.startsWith("h i = 9 ∧ p i = 9"));
 const masked=R.maskLeanPreservingLength(source);
 yes("source.no_proof_escape",!/\b(?:sorry|admit|axiom|native_decide|unsafe|by_contra)\b|Nat\.find/.test(masked));
 yes("source.no_new_transport",!/\b(?:one_ten_to_existing_exit|high_direct_flat_to_existing_exit|reversed_h_to_existing_exit)\b/.test(local.body));
 yes("source.no_new_actual_witness",!/obtain.*Canonical|canonical_unique|Classical\.choose/.test(local.body));
 yes("source.no_new_F_profile",!local.body.includes("actual_growing_cell J f"));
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
 const symbolic=obj("SYMBOLIC");same("symbolic.source",symbolic.source,api.source);same("symbolic.count",symbolic.equations.length,7);
 const norm=p=>Object.fromEntries(Object.entries(p).filter(([k,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));
 for(const e of symbolic.equations){const total={};for(const p of e.inputs)for(const[k,v]of Object.entries(p))total[k]=(total[k]||0)+v;same("symbolic."+e.name+".expected",norm(total),e.expected);same("symbolic."+e.name+".record",norm(total),e.actual);yes("symbolic."+e.name+".pass",e.pass);}
 const consumers=obj("CONSUMERS");same("consumer.source",consumers.source,api.source);same("consumer.no_traversal",consumers.no_fresh_traversal,true);same("consumer.no_cycle",consumers.no_global_cycle_or_descent_claim,true);
 same("consumer.remaining_tau_Q",consumers.remaining_branches.slice(0,3),["tau0/Q(s-8)=1","tau0/Q(s-8)=10","tau1/Q(s-8)=1"]);
 same("scope.parent_first",scope.whole_R469_first,true);same("scope.original17",scope.original17_binders_literal,true);same("scope.new_premise",scope.new_original17_caller_premise,false);same("scope.new_transport",scope.new_transport,false);same("scope.tau",scope.actual_tau,"carry b (s - 8)");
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
 same("argument.ECB_exact",argument.exact_ECB_supply,sup.exact_ECB_supply);same("argument.A_lower_exact",argument.exact_A_lower_supply,sup.exact_A_lower_supply);same("argument.forward_upper_exact",argument.exact_forward_upper_supply,sup.exact_forward_upper_supply);
 const topics=argument.topics;same("topics.count",topics.length,40);
 for(const[k,v]of Object.entries(execution))same("execution."+k,v,0);
 const failures=checks.filter(c=>!c.pass);
 return{schema:"R470_REPRODUCIBLE_SOURCE_REPORT_V1",status:failures.length?"FAILED_SOURCE_DATA_COMPARISONS":"PASS_SOURCE_DATA_ONLY_UNCOMPILED",selection:{source:api.source,public:api.public,full:api.full},counts:{checks:checks.length,passed:checks.length-failures.length,failed:failures.length,own_contracts:9,public_contracts:4,private_contracts:5,imported_contracts:374,total_contracts:383,direct_owner_contracts:ownerCount,direct_owners:manifest.direct_owner_roles.length,inputs:manifest.inputs.length,topics:topics.length,public:[4,72,2],full:[631,7229,362]},topics,checks,failures,execution:{javascript_source_data_check:true,lean:0,native:0,host:0,provider:0,ref:0,enumeration:0},scope};
};
