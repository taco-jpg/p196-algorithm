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
 same("counts.own",own.length,9);same("counts.used",used.length,328);same("counts.total",own.length+used.length,337);
 same("counts.unique",new Set([...own,...used].map(d=>d.owner+":"+d.qualified)).size,337);
 same("source.identity",api.source,H.ident(source));same("public.identity",api.public,H.ident(req("PUBLIC")));same("full.identity",api.full,H.ident(req("FULL")));
 const fields=["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner"];
 const ownFields=[...fields,"offset","opens"],oldContracts=[...pa.used_contracts,...pa.declarations];
 same("parent.contract_count",oldContracts.length,328);
 for(let n=0;n<oldContracts.length;n++)for(const f of fields)same("parent.contract."+n+"."+f,used[n][f],oldContracts[n][f]);
 for(const d of own){const a=E.apiDecl(source,d.name,H.ident(source).git_blob,d.kind);a.body=clean(a.body);a.declaration=clean(a.declaration);for(const f of ownFields)same("own."+d.name+"."+f,d[f],a[f]);}
 let ownerCount=0;
 for(const role of manifest.direct_owner_roles){
  const body=req(role),sha=H.ident(body).git_blob,ds=used.filter(d=>d.owner===sha);yes("owner.used."+role,ds.length>0);
  for(const d of ds){ownerCount++;const a=E.apiDecl(body,d.name,sha,d.kind);a.body=clean(a.body);a.declaration=clean(a.declaration);for(const f of fields)same("owner."+role+"."+d.name+"."+f,d[f],a[f]);}
 }
 same("owners.files",manifest.direct_owner_roles.length,33);same("owners.contracts",ownerCount,190);
 const donor=req("PARENT_SOURCE");
 for(const c of api.copied_private){const a=E.apiDecl(donor,c.name,H.ident(donor).git_blob);same("donor."+c.name+".whole",ownN(c.name).declaration,clean(a.declaration));same("donor."+c.name+".record",c.donor_declaration,clean(a.declaration));}
 same("donor.count",api.copied_private.length,5);
 const pb=P.blocks(req("PUBLIC")),fb=P.blocks(req("FULL")),old=P.blocks(req("PARENT_FULL"));
 const tr=fb.filter(b=>b.proof==="exact Iff.rfl"||b.proof==="exact rfl").length,rec=fb.filter(b=>b.proof.startsWith("funext ")).length,con=fb.filter(b=>b.proof.startsWith("constructor")).length;
 same("public.inventory",[pb.length,pb.reduce((n,b)=>n+b.args.length,0),pb.filter(b=>b.proof==="exact Iff.rfl").length],[4,72,2]);
 same("full.inventory",[fb.length,fb.reduce((n,b)=>n+b.args.length,0),tr+rec+con],[611,6868,352]);same("full.body_partition",[tr,rec,con],[346,5,1]);
 same("full.parent_count",old.length,607);same("full.unique",new Set(fb.map(b=>b.query)).size,611);
 for(let n=0;n<old.length;n++){same("parent.audit."+n+".query",fb[n].query,old[n].query);same("parent.audit."+n+".whole",fb[n].block,old[n].block);}
 const publicOwn=own.filter(d=>!d.header.startsWith("private "));
 same("public.source_count",publicOwn.length,4);
 for(let n=0;n<publicOwn.length;n++){const d=publicOwn[n],b=pb[n];same("public."+n+".query",b.query,d.qualified);same("public."+n+".binders",b.binders,d.binders);same("public."+n+".args",b.args,d.args);same("full.addition."+n,fb[607+n].block,b.block);yes("public."+n+".namespace",b.opens.includes(d.namespace));}
 const gen=Function(req("GENERATOR"))()(I);same("generator.public",gen.public,req("PUBLIC"));same("generator.full",gen.full,req("FULL"));
 const inv=obj("INVERSE");
 same("inverse.source",inv.source.operations[0].text,source);same("inverse.source.empty",source.replace(inv.source.inverse[0].text,""),"");
 same("inverse.public",inv.public_audit.operations[0].text,req("PUBLIC"));same("inverse.public.empty",req("PUBLIC").replace(inv.public_audit.inverse[0].text,""),"");
 let forward=req("PARENT_FULL");for(const op of inv.full_audit.operations){if(op.op==="replace_prefix"){yes("inverse.forward.prefix",forward.startsWith(op.before));forward=op.after+forward.slice(op.before.length);}else if(op.op==="append_exact")forward+=op.text;else throw Error("Unknown forward op");}same("inverse.forward.full",forward,req("FULL"));
 let backward=req("FULL");for(const op of inv.full_audit.inverse){if(op.op==="remove_suffix_exact"){yes("inverse.backward.suffix",backward.endsWith(op.text));backward=backward.slice(0,-op.text.length);}else if(op.op==="replace_prefix"){yes("inverse.backward.prefix",backward.startsWith(op.before));backward=op.after+backward.slice(op.before.length);}else throw Error("Unknown inverse op");}same("inverse.backward.full",backward,req("PARENT_FULL"));


 const point=ownN("SeventeenHighEighteenPriorEightOneZeroLambdaData"),endpoint=ownN("seventeen_high_eighteen_prior_eight_one_zero_lambda"),priorPoint=usedN("SeventeenHighEighteenPriorEightOneTightCutData"),priorEndpoint=usedN("seventeen_high_eighteen_prior_eight_one_tight_cut");
 same("Original17.binders",endpoint.binders,priorEndpoint.binders);same("Original17.args",endpoint.args,priorEndpoint.args);
 same("Original17.whole_parent_first",endpoint.type,"("+priorEndpoint.type+") ∧\n    SeventeenHighEighteenPriorEightOneZeroLambdaData L W P J a r u v q h p g b c e f");
 same("Original17.guard_body",point.body,priorPoint.body.replaceAll("EighteenPriorEightOneTightCutAt","EighteenPriorEightOneZeroLambdaAt"));
 same("Original17.single_parent_call",source.split("have retained := seventeen_high_eighteen_prior_eight_one_tight_cut").length-1,1);
 yes("scope.no_transport_call",!/(?:one_ten_to_existing_exit|earlier_q_one_from_before_flat|reversed_h_to_existing_exit)\s+W/.test(source));
 yes("scope.no_forbidden_placeholder",!/\b(?:sorry|admit|axiom|native_decide|run_tac|unsafe|by_contra)\b|Nat\.find|import Mathlib/.test(source));
 const local=ownN("actual_prior_eight_one_zero_lambda"),localBody=local.body,pred=ownN("EighteenPriorEightOneZeroLambdaAt");
 same("local.arity",local.arity,20);same("local.record_arity",pred.arity,19);
 const splitAnd=s=>{let depth=0,start=0,out=[];for(let n=0;n<s.length;n++){if("([{⟨".includes(s[n]))depth++;else if(")]}⟩".includes(s[n]))depth--;if(depth===0&&s[n]==="∧"){out.push(s.slice(start,n).trim());start=n+1;}}out.push(s.slice(start).trim());return out;};
 const sup=obj("SUPPLY"),parentPred=usedN("EighteenPriorEightOneTightCutAt"),residual=usedN("EighteenPriorEightOneResidualAt"),oldFields=splitAnd(residual.body);
 same("supply.original17",sup.original17.binders,endpoint.binders);same("supply.whole_parent",sup.original17.whole_parent_type,priorEndpoint.type);same("supply.full_local",sup.predicate.whole_body,pred.body);same("supply.quantified_body",sup.quantified_endpoint.whole_body,point.body);
 same("supply.local_fields",sup.predicate.outer_fields,splitAnd(pred.body));same("supply.outer_field_count",sup.predicate.outer_fields.length,3);
 for(const c of sup.owner_contracts){const d=usedN(c.name);for(const f of ["qualified","owner","header","body"])same("supply.contract."+c.name+"."+f,c[f],d[f]);}
 same("local.first_parent",splitAnd(pred.body)[0],"EighteenPriorEightOneTightCutAt L W P J a r u v q h p g b c e f i s j");
 same("local.lambda_zero",splitAnd(pred.body)[1],"carry a (s - 6) = 0");same("local.beta_one",splitAnd(pred.body)[2],"carry b (L - (s - 7)) = 1");
 same("parent.tight_field",splitAnd(parentPred.body)[1],"carry a (s - 6) + carry b (L - (s - 7)) = 1");
 same("parent.residual_count",oldFields.length,34);same("parent.twelve",oldFields[1],"12 ≤ s");
 const entry=splitAnd(usedN("EighteenPriorEightEntryAt").body);same("entry.fields",entry.length,15);
 const expectedDeep="((q (s - 6) = 1";
 yes("entry.Q1_mode",entry[14].startsWith(expectedDeep));yes("entry.Q10_mode",entry[14].includes("q (s - 6) = 10 ∧ r (s - 6) = 15 ∧ u (s - 6) = 12 ∧ v (s - 6) = 5"));
 for(const token of ["carry r (s - 6) = 1 ∧ carry r (W - (s - 6)) = 1","carry u (s - 6) = 0 ∧ carry u (W - (s - 6)) = 1","carry v (s - 6) = 0 ∧ carry v (W - (s - 6)) = 0","carry q (s - 5) = 1 ∧ carry q (W - (s - 6)) = 1"])yes("entry.deep_actual_ports."+token,entry[14].includes(token)&&localBody.includes(token));
 same("context.actual_Q_contract",usedN("SameGrowingCoupledContext").body,"P = W + 1 ∧ Admissible W q ∧ carry q W = 1 ∧\n  (∀ i, i < P → nextColumns q W i = h i) ∧\n  SameCoupledContext P h p g");
 same("supply.joint_outer",splitAnd(usedN("EighteenJointOuterData").body)[0],"EighteenJointCData L a b c s");
 same("supply.joint_C",splitAnd(usedN("EighteenJointCData").body)[0],"EighteenJointBData L a b s");
 same("supply.early_B",splitAnd(usedN("EighteenJointBData").body)[1],"ActualBInverseWindow L a b (s - 2)");
 same("supply.B_incoming",splitAnd(usedN("ActualBInverseWindow").body)[2],"EightAcceptedIncoming L a b");
 same("supply.early_C",splitAnd(usedN("EighteenJointCData").body)[1],"ActualCInverseWindow L b c (s - 2)");
 same("supply.C_incoming",splitAnd(usedN("ActualCInverseWindow").body)[2],"EightSevenSecondIncoming L b c");
 same("supply.EF_width",splitAnd(usedN("EightSevenOuterIncoming").body)[0],"J + 1 = L");
 for(const token of ["rcases old with ⟨residual, tight⟩","have eta := zeroBits.1","have shared := eta.1","have flat := shared.1","have transported := flat.1","have qTen : q (s - 6) = 10 := transported.2.1","have hNine : h (s - 6) = 9 := transported.2.2.1","have earlier := transported.1","have outer := earlier.1","have entry := outer.2.1","have system := precursor.1","rcases ctx with ⟨widthP, aq, endQ, mapQ, _coupled⟩","have earlyB := joint.1.1.2.1","have earlyC := joint.1.2.1"])yes("local.supplier."+token,localBody.includes(token));
 for(const token of ["oldestF","precedingFCuts","oldestE","oldestC","oldestB","priorA","oldestACuts","priorR","priorU","priorV","currentQ","priorQCuts"])yes("local.room_before."+token,localBody.indexOf("have room :")>=0&&localBody.indexOf("have room :")<localBody.indexOf("have "+token+" :="));
 for(const token of ["nextDeep","previousDeep","nextPrevious","previousPrevious","nextOldest","previousOldest","priorFRef","priorARef","priorQRef"])yes("local.index."+token,localBody.includes("have "+token+" :"));
 for(const token of ["actual_growing_cell J f (s - 8) af endF","folded_carry_transition f J (s - 9)","actual_ng_cell L e (s - 8) ae endE","actual_ng_cell L c (s - 8) ac endC","actual_ng_cell L b (s - 8) ab endB","actual_growing_cell L a (s - 7) aa endA","folded_carry_transition a L (s - 8)","actual_ng_cell W r (s - 7) ar endR","actual_ng_cell W u (s - 7) au endU","actual_ng_cell W v (s - 7) av endV","actual_growing_cell W q (s - 6) aq endQ","folded_carry_transition q W (s - 7)"])yes("local.actual_call."+token,localBody.includes(token));
 for(const token of ["have lambdaOne : carry a (s - 6) = 1","have betaZero : carry b (L - (s - 7)) = 0","have rhoOne : carry c (L - (s - 7)) = 1","have aPreviousEighteen : a (s - 7) = 18","have aPreviousBackOne : carry a (L - (s - 7)) = 1","have fOldestFive : f (s - 8) = 5 + 9 * carry f (s - 7)"])yes("local.rejected_mode."+token,localBody.includes(token));
 for(const token of ["rw [priorFRef, fOldestBack] at precedingFCuts","have priorFBack := precedingFCuts.2","have priorFCap := af.2.2.1 (s - 9)","have eOldestLower : 4 ≤ e (s - 8)","rw [nextOldest, priorARef, aPreviousBackOne] at oldestACuts","rw [nextPrevious, priorQRef, qDeepBack] at priorQCuts","have priorQLow := priorQCuts.1","have priorQBack := priorQCuts.2","have priorQLowBound := cq (s - 7)"])yes("local.actual_quotient."+token,localBody.includes(token));
 const bounds=[["cOldestLower","8 ≤ c (s - 8)"],["cOldestUpper","c (s - 8) ≤ 9"],["priorQValues","q (s - 7) = 8 ∨ q (s - 7) = 17"],["cValues","c (s - 8) = 8 ∨ c (s - 8) = 9"]];
 for(const[n,t]of bounds)yes("local.bound."+n,localBody.includes("have "+n+" : "+t+" := by omega"));
 const first=localBody.slice(localBody.indexOf("rcases cValues with eight | nine"),localBody.indexOf("      · have cOneBack")),second=localBody.slice(localBody.indexOf("      · have cOneBack"));
 for(const token of ["have bAtLeastSeventeen : 17 ≤ b (s - 8)","have aAtLeastFourteen : 14 ≤ a (s - 8)","have rFourteen : r (s - 7) = 14","have uNine : u (s - 7) = 9","have vNine : v (s - 7) = 9","have qEighteen : q (s - 7) = 18"])yes("case.C8."+token,first.includes(token));
 for(const token of ["have bNine : b (s - 8) = 9","have aNine : a (s - 8) = 9","have rNine : r (s - 7) = 9","have uZero : u (s - 7) = 0","have vSmall : v (s - 7) ≤ 2","have qSmall : q (s - 7) ≤ 5"])yes("case.C9."+token,second.includes(token));
 yes("local.retains_parent",localBody.endsWith("exact ⟨saved, lambdaZero, by omega⟩"));
 yes("local.no_non_nine_inverse",!/\b(?:cell_inverse|quotient_pair_off_nine)\b/.test(localBody));
 yes("local.no_new_scalar_classifier",own.filter(d=>d.header.startsWith("private ")).every(d=>["Cell","actual_ng_cell","GCell","actual_growing_eq","actual_growing_cell"].includes(d.name)));
 const sym=obj("SYMBOLIC");same("symbolic.count",sym.equations.length,6);
 function norm(o){return Object.fromEntries(Object.entries(o).filter(([,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));}
 for(const eq of sym.equations){const total={};for(const row of eq.inputs)for(const[k,v]of Object.entries(row))total[k]=(total[k]||0)+v;same("symbolic."+eq.name+".expected",norm(total),eq.expected);same("symbolic."+eq.name+".actual",eq.actual,norm(total));same("symbolic."+eq.name+".pass",eq.pass,true);}
 same("symbolic.source",sym.source,H.ident(source));same("supply.remaining_modes",sup.remaining_modes.map(x=>[x.lambda,x.beta,x.rho,x.A,x.B,x.C,x.E]),[[0,1,0,9,9,9,4],[0,1,1,9,9,14,7]]);
 same("scope.no_recurrence",api.scope.no_recurrence_claim,true);same("scope.no_new_witness",api.scope.no_new_original_history_witness,true);
 const deps=obj("DEPENDENCIES");same("dependency.parent.source",deps.parent.source,H.ident(req("PARENT_SOURCE")));same("dependency.parent.pending",deps.parent.independent_peer,"R464_REVIEW_ACTIVE_AT_CONSTRUCTION");
 same("dependency.parent.complete",deps.parent.complete,H.ident(req("PARENT_COMPLETE")));same("dependency.parent.receipt",deps.parent.receipt,H.ident(req("PARENT_RECEIPT")));
 const pc=obj("PARENT_COMPLETE");same("dependency.parent.member_count",deps.parent.members.length,pc.members.length);
 for(let n=0;n<pc.members.length;n++){const m=pc.members[n];same("dependency.parent.member."+n,H.ident(m.body),m.identity);same("dependency.parent.join."+n,deps.parent.members[n].identity,m.identity);}
 const cp=obj("R463_PEER_COMPLETE"),dp=deps.later_R463_peer,dd=obj("R463_PEER_DECISION"),dr=obj("R463_PEER_RECEIPT");
 same("dependency.R463.complete",dp.complete,H.ident(req("R463_PEER_COMPLETE")));same("dependency.R463.decision",dp.decision,H.ident(req("R463_PEER_DECISION")));same("dependency.R463.receipt",dp.receipt,H.ident(req("R463_PEER_RECEIPT")));same("dependency.R463.selected",dd.selected.source,H.ident(req("R463_SOURCE")));same("dependency.R463.receipt_complete",dr.complete,dp.complete);same("dependency.R463.receipt_decision",dr.decision,dp.decision);same("dependency.R463.member_count",dp.members.length,cp.members.length);
 for(let n=0;n<cp.members.length;n++){const m=cp.members[n];same("dependency.R463.member."+n,H.ident(m.body),m.identity);same("dependency.R463.join."+n,dp.members[n].identity,m.identity);same("dependency.R463.role."+n,dp.members[n].role,m.role);}
 for(const d of deps.source_owner_readback)same("dependency.owner."+d.role,d.identity,H.ident(req(d.role)));
 const correction=obj("SUPPLY_CORRECTION"),initial=obj("SUPPLY_INITIAL");
 same("metadata.initial",correction.before,H.ident(req("SUPPLY_INITIAL")));same("metadata.selected",correction.after,H.ident(req("SUPPLY")));
 same("metadata.path",correction.operations[0].path,"/same_supply/A_B_C_E_F");same("metadata.before",correction.operations[0].before,initial.same_supply.A_B_C_E_F);same("metadata.after",correction.operations[0].after,sup.same_supply.A_B_C_E_F);
 const forwardSupply=JSON.parse(req("SUPPLY_INITIAL"));forwardSupply.same_supply.A_B_C_E_F=correction.operations[0].after;same("metadata.forward",JSON.stringify(forwardSupply,null,2)+"\n",req("SUPPLY"));
 const reverseSupply=JSON.parse(req("SUPPLY"));reverseSupply.same_supply.A_B_C_E_F=correction.inverse[0].after;same("metadata.inverse",JSON.stringify(reverseSupply,null,2)+"\n",req("SUPPLY_INITIAL"));
 same("metadata.source_unchanged",correction.source_unchanged,H.ident(source));same("metadata.public_unchanged",correction.public_unchanged,H.ident(req("PUBLIC")));same("metadata.full_unchanged",correction.full_unchanged,H.ident(req("FULL")));same("metadata.api_unchanged",correction.api_unchanged,H.ident(req("API")));
 const history=obj("HISTORY");same("history.source",history.source,H.ident(source));same("history.status",history.status,"SOURCE_UNCHANGED_METADATA_CORRECTION_PRESERVED");
 const topics=obj("ARGUMENT").topics;same("topics.count",topics.length,36);
 const failures=checks.filter(c=>!c.pass);
 return{schema:"R465_REPRODUCIBLE_SOURCE_REPORT_V1",status:failures.length?"FAILED_SOURCE_DATA_COMPARISONS":"PASS_SOURCE_DATA_ONLY_UNCOMPILED",selection:{source:api.source,public:api.public,full:api.full},counts:{checks:checks.length,passed:checks.length-failures.length,failed:failures.length,own_contracts:9,public_contracts:4,private_contracts:5,imported_contracts:328,total_contracts:337,direct_owner_contracts:ownerCount,direct_owners:manifest.direct_owner_roles.length,inputs:manifest.inputs.length,topics:topics.length,public:[4,72,2],full:[611,6868,352]},topics,checks,failures,execution:{javascript_source_data_check:true,lean:0,native:0,host:0,provider:0,ref:0,enumeration:0},scope:api.scope};
};