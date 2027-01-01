"use strict";
return function review(I,M){
 const get=k=>{if(typeof I[k]!=="string")throw Error("Missing exact input "+k);return I[k];};
 const obj=k=>JSON.parse(get(k)),Z=obj("HELPERS"),H=Function(Z.H)();
 const R=Function(Z.R+";return {maskLeanPreservingLength};")();
 const E=Function(Z.R+"\n"+Z.E+"\nscanLean=maskLeanPreservingLength;return {apiDecl,binderArgs};")();
 const P=Function(get("PARSER"))(),clean=s=>s===null?null:s.slice(0,R.maskLeanPreservingLength(s).trimEnd().length).trimEnd();
 const checks=[],eq=(id,a,b)=>{const pass=JSON.stringify(a)===JSON.stringify(b);checks.push(pass?{id,pass}:{id,pass,actual:a,expected:b});};
 const yes=(id,a)=>eq(id,!!a,true),one=(xs,p,n)=>{const ds=xs.filter(p);if(ds.length!==1)throw Error(n+": "+ds.length);return ds[0];};
 const source=get("SOURCE"),api=obj("API"),pa=obj("PARENT_API"),own=api.declarations,used=api.used_contracts;
 const all=[...own,...used],byName=n=>one(own.some(d=>d.name===n)?own:used,d=>d.name===n,n),roles=new Map(M.inputs.map(x=>[x.identity.git_blob,x.role]));
 const hashCache=new Map(),ident=s=>{if(!hashCache.has(s))hashCache.set(s,H.ident(s));return hashCache.get(s);};
 for(const x of M.inputs){const h=ident(get(x.role));for(const f of ["bytes","sha256","git_blob"])eq("identity."+x.role+"."+f,h[f],x.identity[f]);}
 eq("selected.source",api.source,ident(source));eq("selected.public",api.public,ident(get("PUBLIC")));eq("selected.full",api.full,ident(get("FULL")));
 eq("inventory.own",own.length,9);eq("inventory.imported",used.length,355);eq("inventory.total",all.length,364);
 eq("inventory.unique",new Set(all.map(d=>d.owner+"|"+d.qualified)).size,364);
 const fields=["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"];
 for(const d of own){const a=E.apiDecl(source,d.name,api.source.git_blob,d.kind);a.body=clean(a.body);a.declaration=clean(a.declaration);for(const f of fields)eq("fresh.own."+d.name+"."+f,a[f],d[f]);eq("fresh.own."+d.name+".literal_slice",source.slice(d.offset,d.offset+d.declaration.length),d.declaration);}
 const prior=[...pa.used_contracts,...pa.declarations];eq("inherited.parent_inventory",prior.length,355);
 for(let n=0;n<prior.length;n++)for(const f of fields)eq("inherited.exact_contract."+n+"."+f,used[n][f],prior[n][f]);
 const freshNames=["EighteenPriorEightOneDeltaOneAt","EighteenPriorEightOneRhoOneAt","EighteenPriorEightOneZeroLambdaAt","EighteenPriorEightOneTightCutAt","EighteenPriorEightOneResidualAt","EighteenPriorEightOneZeroBitsAt","EighteenPriorEightOneZeroEtaAt","EighteenPriorEightOneSharedCutsAt","EighteenPriorEightOneFlatAt","EighteenPriorEightOneTransportAt","EighteenPriorEightEarlierAt","EighteenPriorEightOuterAt","EighteenPriorEightEntryAt","HighEighteenEntryPrecursorAt","EightEntrySystem","SameGrowingCoupledContext","SameCoupledContext","GrowingCoupledNineAt","CoupledNineAt","NineBandAt","FlatNineAt","OneTenPhaseAt","OneTenMiddleAt","OneTenReturnAt","OneTenTwoStepData","Admissible","carry_bounded","folded_carry_transition","next_column_no_overflow","next_column_overflow_interior","EighteenJointOuterData","EighteenJointCData","EighteenJointBData","ActualBInverseWindow","ActualCInverseWindow","EightAcceptedIncoming","EightSevenSecondIncoming","EightSevenOuterIncoming"];
 for(const name of freshNames){const d=byName(name),role=roles.get(d.owner);yes("fresh.supplier."+name+".pinned_owner",typeof role==="string");const s=get(role),a=E.apiDecl(s,d.name,d.owner,d.kind);a.body=clean(a.body);a.declaration=clean(a.declaration);for(const f of fields.slice(0,12))eq("fresh.supplier."+name+"."+f,a[f],d[f]);yes("fresh.supplier."+name+".whole_literal",s.includes(d.declaration));}
 const donor=get("PARENT_SOURCE");eq("literal_helpers.count",api.copied_private.length,5);
 for(const c of api.copied_private){const a=E.apiDecl(donor,c.name,ident(donor).git_blob);eq("literal_helpers."+c.name,byName(c.name).declaration,clean(a.declaration));}
 const blocks=P.blocks(get("PUBLIC")),full=P.blocks(get("FULL")),parent=P.blocks(get("PARENT_FULL"));
 const bodies=bs=>{const terminal=bs.filter(b=>["exact Iff.rfl","exact rfl"].includes(b.proof)).length,recursive=bs.filter(b=>b.proof.startsWith("funext ")).length,constructor=bs.filter(b=>b.proof.startsWith("constructor")).length;return[terminal+recursive+constructor,terminal,recursive,constructor];};
 eq("audit.public_inventory",[blocks.length,blocks.reduce((n,b)=>n+b.args.length,0),...bodies(blocks)],[4,72,2,2,0,0]);
 eq("audit.full_inventory",[full.length,full.reduce((n,b)=>n+b.args.length,0),...bodies(full)],[623,7084,358,352,5,1]);
 eq("audit.parent_inventory",parent.length,619);eq("audit.query_uniqueness",new Set(full.map(b=>b.query)).size,623);
 for(let n=0;n<parent.length;n++){eq("audit.inherited."+n+".whole",full[n].block,parent[n].block);eq("audit.inherited."+n+".axiom_query",full[n].query,parent[n].query);}
 const publicOwn=own.filter(d=>!d.header.startsWith("private "));eq("audit.public_contracts",publicOwn.length,4);
 for(let n=0;n<publicOwn.length;n++){const d=publicOwn[n],b=blocks[n],expectedType=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔\n  ("+d.body+")":d.type;eq("audit.fresh."+n+".query",b.query,d.qualified);eq("audit.fresh."+n+".binders",b.binders,d.binders);eq("audit.fresh."+n+".args",b.args,d.args);eq("audit.fresh."+n+".full_type_or_body",b.type,expectedType);eq("audit.fresh."+n+".proof",b.proof,d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" "));yes("audit.fresh."+n+".own_namespace",b.opens.includes(d.namespace));eq("audit.fresh."+n+".full_appended",full[619+n].block,b.block);}
 const gen=Function(get("GENERATOR"))()(I);eq("generator.public",gen.public,get("PUBLIC"));eq("generator.full",gen.full,get("FULL"));
 const inv=obj("INVERSE");eq("inverse.source.forward",inv.source.operations[0].text,source);eq("inverse.source.reverse",""+source.replace(inv.source.inverse[0].text,""),"");eq("inverse.public.forward",inv.public_audit.operations[0].text,get("PUBLIC"));eq("inverse.public.reverse",get("PUBLIC").replace(inv.public_audit.inverse[0].text,""),"");
 function apply(s,ops,label){for(let n=0;n<ops.length;n++){const op=ops[n];if(op.op==="replace_prefix"){yes(label+"."+n+".prefix",s.startsWith(op.before));s=op.after+s.slice(op.before.length);}else if(op.op==="append_exact")s+=op.text;else if(op.op==="remove_suffix_exact"){yes(label+"."+n+".suffix",s.endsWith(op.text));s=s.slice(0,-op.text.length);}else throw Error(op.op);}return s;}
 eq("inverse.full.forward",apply(get("PARENT_FULL"),inv.full_audit.operations,"forward"),get("FULL"));eq("inverse.full.reverse",apply(get("FULL"),inv.full_audit.inverse,"reverse"),get("PARENT_FULL"));


 const main=byName("seventeen_high_eighteen_prior_eight_one_earlier_middle"),parentMain=byName("seventeen_high_eighteen_prior_eight_one_delta_one"),data=byName("SeventeenHighEighteenPriorEightOneEarlierMiddleData"),parentData=byName("SeventeenHighEighteenPriorEightOneDeltaOneData"),local=byName("actual_prior_eight_one_earlier_middle"),record=byName("EighteenPriorEightOneEarlierMiddleAt");
 eq("endpoint.original17.binders",main.binders,parentMain.binders);eq("endpoint.original17.arguments",main.args,parentMain.args);eq("endpoint.original17.arity",main.arity,17);
 eq("endpoint.whole_parent_first",main.type,"("+parentMain.type+") ∧\n    SeventeenHighEighteenPriorEightOneEarlierMiddleData L W P J a r u v q h p g b c e f");
 eq("endpoint.quantified_guards",data.body,parentData.body.replaceAll("EighteenPriorEightOneDeltaOneAt","EighteenPriorEightOneEarlierMiddleAt"));
 eq("endpoint.parent_call_once",main.body.split("have retained := seventeen_high_eighteen_prior_eight_one_delta_one").length-1,1);
 eq("endpoint.local_call_once",main.body.split("exact actual_prior_eight_one_earlier_middle").length-1,1);
 eq("local.input_arity",local.arity,20);eq("local.predicate_arity",record.arity,19);
 const split=s=>{let d=0,p=0,a=[];for(let i=0;i<s.length;i++){if("([{⟨".includes(s[i]))d++;else if(")]}⟩".includes(s[i]))d--;if(s[i]==="∧"&&d===0){a.push(s.slice(p,i).trim());p=i+1;}}a.push(s.slice(p).trim());return a;};
 const profile=[
 "EighteenPriorEightOneDeltaOneAt L W P J a r u v q h p g b c e f i s j",
 "FlatNineAt P h p g (s - 7)",
 "OneTenMiddleAt W P q h p g u v (s - 7) 1 1 (carry b (s - 8))",
 "OneTenReturnAt W P q h p g u v (s - 6) 1 1 (carry b (s - 8))",
 "carry h (s - 7) = 0","carry h (P - (s - 7)) = 1",
 "carry p (s - 7) = 0","carry p (P - (s - 7)) = 1",
 "(q (s - 8) = 1 ∨ q (s - 8) = 10)",
 "carry q (s - 7) = q (s - 8) / 10",
 "carry q (W - (s - 8)) = q (s - 8) / 10",
 "(q (s - 8) = 1 →\n    r (s - 8) = 4 + 3 * carry b (s - 8) ∧\n    u (s - 8) = 10 + 5 * carry b (s - 8) ∧\n    v (s - 8) = 10 * carry b (s - 8) ∧\n    carry r (s - 8) = 1 - carry b (s - 8) ∧\n    carry r (W - (s - 8)) = 0 ∧\n    carry u (s - 8) = 0 ∧ carry u (W - (s - 8)) = 1 ∧\n    carry v (s - 8) = 1 ∧ carry v (W - (s - 8)) = carry b (s - 8))",
 "(q (s - 8) = 10 →\n    r (s - 8) = 5 + 3 * carry b (s - 8) ∧\n    u (s - 8) = 12 + 5 * carry b (s - 8) ∧\n    v (s - 8) = 5 + 10 * carry b (s - 8) ∧\n    carry r (s - 8) = 1 - carry b (s - 8) ∧\n    carry r (W - (s - 8)) = 0 ∧\n    carry u (s - 8) = 1 ∧ carry u (W - (s - 8)) = 1 ∧\n    carry v (s - 8) = 0 ∧ carry v (W - (s - 8)) = carry b (s - 8))"
 ];
 eq("local.complete_profile",split(record.body),profile);
 const proofFields=["saved","earlierFlat","earlierMiddle","sameReturn","hZeroIn","hOneInner","pZeroIn","pOneInner","qEarlierValues","qEarlierOut","qEarlierBack","earlierOne","earlierTen"];
 eq("local.ordered_constructor",local.body.slice(local.body.lastIndexOf("exact ⟨")).replace(/\s+/g,""),("exact ⟨"+proofFields.join(",")+"⟩").replace(/\s+/g,""));
 const supplied=obj("SUPPLY");eq("supply.complete_predicate",supplied.predicate.whole_body,record.body);eq("supply.ordered_fields",supplied.predicate.outer_fields,profile);eq("supply.proof_fields",supplied.predicate.proof_fields,proofFields);
 const phaseData=split(byName("EighteenPriorEightOneTransportAt").body),earlier=split(byName("EighteenPriorEightEarlierAt").body),oneTwo=split(byName("OneTenTwoStepData").body),onePhase=split(byName("OneTenPhaseAt").body),growing=split(byName("GrowingCoupledNineAt").body),coupled=split(byName("CoupledNineAt").body);
 eq("projection.transport_phase",phaseData[5],"OneTenTwoStepData W P q h p g u v (s - 6) j 0 1 0");
 eq("projection.two_step_first",oneTwo[0],"OneTenPhaseAt W P q h p g u v i a m n");
 eq("projection.phase_flat",onePhase[3],"FlatNineAt P h p g i");
 eq("projection.previous_growing",earlier[3],"GrowingCoupledNineAt W P q h p g (s - 7)");
 eq("projection.growing_coupled",growing[0],"CoupledNineAt P h p g i");
 eq("projection.coupled_nine",coupled[0],"NineBandAt P h p g i");
 const phaseNodes=[
 "have phaseData := transported.2.2.2.2.2.1",
 "have phaseAtT := phaseData.1",
 "have currentFlat := phaseAtT.2.2.2.1",
 "have previousBand := earlier.2.2.2.1",
 "have currentNine := previousBand.1.1.1",
 "refine ⟨hNineEarlier, pNineEarlier, previousBand.1.1, ?_, ?_, ?_, ?_⟩"
 ];
 for(const s of phaseNodes)yes("projection.actual_use."+s,local.body.includes(s));
 const expectedNext=[
 "have nextDeep : s - 6 + 1 = s - 5 := by omega",
 "have previousDeep : (s - 6) - 1 = s - 7 := by omega",
 "have nextPrevious : s - 7 + 1 = s - 6 := by omega",
 "have previousPrevious : (s - 7) - 1 = s - 8 := by omega",
 "have nextOldest : s - 8 + 1 = s - 7 := by omega",
 "have previousOldest : (s - 8) - 1 = s - 9 := by omega",
 "have nextEarlier : s - 9 + 1 = s - 8 := by omega",
 "have priorFRef : J - 1 - (s - 9) = J - (s - 8) := by omega",
 "have priorARef : L - 1 - (s - 8) = L - (s - 7) := by omega",
 "have priorQRef : W - 1 - (s - 7) = W - (s - 6) := by omega",
 "have qPriorRef : W - 1 - (s - 8) = W - (s - 7) := by omega"
 ];
 for(const s of expectedNext)yes("indices."+s,local.body.includes(s));
 const roomAt=local.body.indexOf("have room : s + 1 < L := by omega");
 yes("room.present",roomAt>=0);for(const call of ["have nextHC := actual_ng_cell","have nextPC := actual_ng_cell","have hc := actual_ng_cell","have pc := actual_ng_cell","have qCell := actual_growing_cell","have earlierR := actual_ng_cell","have earlierU := actual_ng_cell","have earlierV := actual_ng_cell"])yes("room.before."+call,roomAt<local.body.indexOf(call));
 const actualCalls=[
 "actual_ng_cell P h (s - 6) ah endH (by omega)",
 "actual_ng_cell P p (s - 6) ap endP (by omega)",
 "actual_ng_cell P h (s - 7) ah endH (by omega)",
 "actual_ng_cell P p (s - 7) ap endP (by omega)",
 "actual_growing_cell W q (s - 7) aq endQ",
 "folded_carry_transition q W (s - 8) (by omega) aq.2.2.2.1",
 "actual_ng_cell W r (s - 8) ar endR (by omega)",
 "actual_ng_cell W u (s - 8) au endU (by omega)",
 "actual_ng_cell W v (s - 8) av endV (by omega)"
 ];
 for(const s of actualCalls)yes("physical.calls."+s,local.body.includes(s));
 for(const s of ["rPreviousLowZero, rPreviousBackOne] at earlierR","uPreviousLowOne, uPreviousBackZero] at earlierU","vPreviousLow, vPreviousBackZero] at earlierV","rw [nextOldest, qPriorRef, qPreviousBack] at qEarlierCuts","qPreviousValue, qPreviousLow, qPreviousBack] at qCell"])yes("physical.shared_cuts."+s,local.body.includes(s));
 const flatParts=split(byName("FlatNineAt").body),middleParts=split(byName("OneTenMiddleAt").body);
 eq("phase.flat.complete_count",flatParts.length,7);eq("phase.middle.complete_count",middleParts.length,8);
 eq("phase.middle.flat",middleParts[3],"FlatNineAt P h p g i");eq("phase.middle.growing",middleParts[4],"GrowingCoupledNineAt W P q h p g i");
 eq("phase.middle.ordinary_u",middleParts[5],"carry u (i + 1) = 1 - a");eq("phase.middle.ordinary_v",middleParts[6],"carry v (i + 1) = 0");
 for(const s of ["refine ⟨by decide, by decide, tauBound, earlierFlat, previousBand, ?_, ?_, ?_⟩","simpa [tauZero] using phaseAtT","simpa [tauOne] using phaseAtT","have qEarlierValues : q (s - 8) = 1 ∨ q (s - 8) = 10 := by omega","have qEarlierOut : carry q (s - 7) = q (s - 8) / 10 := by omega","have qEarlierBack : carry q (W - (s - 8)) = q (s - 8) / 10 := by omega"])yes("phase.full_actual_constructor."+s,local.body.includes(s));
 const hpSpan=inv.hp_history_span;
 eq("donor.hp_owner",hpSpan.owner,ident(get("R457_SOURCE")).git_blob);yes("donor.hp_before",get("R457_SOURCE").includes(hpSpan.before));yes("donor.hp_after",local.body.includes(hpSpan.after));
 const replacements={"s - 5":"s - 6","s - 6":"s - 7","currentNext":"nextPrevious","currentBand":"previousBand","nextFlat":"currentFlat"};
 eq("donor.hp_exact_replacement_map",hpSpan.changes,replacements);
 const keys=Object.keys(replacements).sort((a,b)=>b.length-a.length),rx=new RegExp(keys.map(k=>k.replace(/[.*+?^$()|[\]\\]/g,"\\$&")).join("|"),"g");
 eq("donor.hp_simultaneous_transform",hpSpan.before.replace(rx,x=>replacements[x]),hpSpan.after);
 for(const token of ["intro k hk exited before i data","intro count positive bounded walk eighteen","precursorSupply regularNine uOutZero vOutOne nextVFourteen kappa","priorSupply bHigh aFirst bFirst aLast cLow","have earlier := prior.2 eightValue","have sameCuts := earlier.2 qTen hNine","i (i + 2 * count) (3 + k) sameCuts"])yes("scope.endpoint_same_supply."+token,main.body.includes(token));
 const sym=obj("SYMBOLIC"),canonical=x=>Object.fromEntries(Object.keys(x).filter(k=>x[k]!==0).sort().map(k=>[k,x[k]]));eq("symbolic.equation_count",sym.equations.length,7);
 for(const e of sym.equations){const sum={};for(const terms of e.inputs)for(const[k,v]of Object.entries(terms))sum[k]=(sum[k]||0)+v;eq("symbolic.independent_sum."+e.name,canonical(sum),canonical(e.expected));eq("symbolic.preserved_actual."+e.name,canonical(e.actual),canonical(sum));}
 function header(s){const m=R.maskLeanPreservingLength(s),lines=m.split("\n");let p=0,first=null,late=[],imports=[];for(const l of lines){const t=l.trim();if(t){if(/^import\s/.test(t)){imports.push(p);if(first!==null)late.push(p);}else if(t!=="prelude"&&first===null)first=p;}p+=l.length+1;}return{length:m.length,imports,late,first};}
 for(const role of ["SOURCE","PUBLIC","FULL"]){const b=get(role),option=b.indexOf("set_option autoImplicit false"),first=role==="SOURCE"?b.indexOf("\nprivate def "):b.search(/^example\b/m),h=header(b);yes("visibility."+role+".explicit_autoImplicit_false",option>=0);yes("visibility."+role+".option_before_assertions",option<first&&first>=0);eq("visibility."+role+".mask_length",h.length,b.length);eq("visibility."+role+".late_imports",h.late,[]);}
 eq("scope.private_helpers_only",own.filter(d=>d.header.startsWith("private ")).map(d=>d.name),["Cell","actual_ng_cell","GCell","actual_growing_eq","actual_growing_cell"]);
 const mask=R.maskLeanPreservingLength(source);eq("mask.length",mask.length,source.length);yes("scope.no_placeholder",!/\b(?:sorry|admit|axiom|native_decide|run_tac|unsafe|by_contra)\b/.test(mask));yes("scope.no_new_transport",!/(?:one_ten_to_existing_exit|earlier_q_one_from_before_flat)\s+W/.test(mask));yes("scope.no_R9_cast",!/\bEarlierQOneActualPorts\b/.test(mask));
 eq("scope.direct_import",source.split("\n").filter(x=>x.startsWith("import ")),["import "+pa.module]);
 for(const[role,expected]of[["AUTHOR_COMPLETE",18],["PARENT_PEER_COMPLETE",10]]){const C=obj(role);eq("custody."+role+".members",C.members.length,expected);for(const m of C.members)eq("custody."+role+"."+m.role,ident(m.body),m.identity);}
 const peer=obj("PARENT_PEER_DECISION"),pr=obj("PARENT_PEER_RECEIPT"),dependency=obj("REVIEW_DEPENDENCY");yes("dependency.parent_selected",get("PARENT_PEER_DECISION").includes(ident(get("PARENT_SOURCE")).git_blob));yes("dependency.parent_api",get("PARENT_PEER_DECISION").includes(ident(get("PARENT_API")).git_blob));eq("dependency.construction_pending",obj("DEPENDENCIES").parent.independent_peer,"R467_NOT_CLOSED_AT_CONSTRUCTION");
 eq("dependency.closed_peer_decision",peer.decision,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
 eq("dependency.current_complete",dependency.closed_peer.complete,ident(get("PARENT_PEER_COMPLETE")));eq("dependency.current_decision",dependency.closed_peer.decision,ident(get("PARENT_PEER_DECISION")));eq("dependency.current_receipt",dependency.closed_peer.receipt,ident(get("PARENT_PEER_RECEIPT")));eq("dependency.receipt_complete",pr.complete,ident(get("PARENT_PEER_COMPLETE")));eq("dependency.receipt_decision",pr.decision,ident(get("PARENT_PEER_DECISION")));eq("dependency.peer_members",dependency.members,obj("PARENT_PEER_COMPLETE").members.map(m=>({role:m.role,identity:m.identity})));
 const ar=obj("AUTHOR_REPORT"),rr=obj("REVIEW_AUTHOR_REPRODUCTION");eq("author.counts",[ar.counts.checks,ar.counts.passed,ar.counts.failed],[9186,9186,0]);eq("author.reproduced",rr.byte_exact,true);eq("author.observed_hash",rr.observed_report,ident(get("AUTHOR_REPORT")));eq("author.published_hash",rr.published_report,ident(get("AUTHOR_REPORT")));eq("author.memoized_wrapper",rr.transparent_hash_cache.wrapper,ident(get("REPLAY_WRAPPER")));eq("author.checker_bytes_unchanged",rr.transparent_hash_cache.checker_text_unchanged,true);eq("author.input_bytes_unchanged",rr.transparent_hash_cache.input_bytes_unchanged,true);eq("author.all_assertions_executed",rr.transparent_hash_cache.all_assertions_executed,true);eq("author.hash_call_accounting",rr.transparent_hash_cache.stats.hash_computations+rr.transparent_hash_cache.stats.cache_hits,rr.transparent_hash_cache.stats.hash_calls);
 const math=obj("REVIEW_MATH");eq("math.topic_count",math.topics.length,36);yes("math.all_source_pass",math.topics.every(x=>x.status==="PASS_SOURCE_INSPECTION"));eq("math.findings",math.findings,[]);for(const t of math.topics){eq("math.owner."+t.topic,byName(t.declaration).owner,t.owner);yes("math.exact_span."+t.topic,byName(t.declaration).declaration.includes(t.needle));}
 eq("source.selected_native",api.execution.native,0);

 const observation=obj("AUTHOR_REPRODUCTION_OBSERVATION");
 eq("history.author_wrapper_error",observation.observed_error,"Error: Missing exact input HELPERS");
 eq("history.author_candidate_changes",observation.candidate_changes,[]);
 const fail=checks.filter(x=>!x.pass);
 return{schema:"R468_INDEPENDENT_REPORT_V1",status:fail.length?"CHANGES_REQUESTED_OR_OBSERVER_REVIEW_REQUIRED":"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED",counts:{checks:checks.length,passed:checks.length-fail.length,failed:fail.length,inputs:M.inputs.length,new_contracts:9,fresh_supplier_interfaces:freshNames.length,inherited_exact_contracts:355,total_contracts:364,new_public_assertions:4,inherited_audit_assertions:619,full_audit_assertions:623,full_arguments:7084,complete_bodies:358,terminal_rfl_subset:352,mathematical_topics:36},checks,failures:fail,scope:"Nine fresh declarations and38 exact actual interfaces inspected; closed R467 mathematics reused through all355 complete contracts and619 literal assertions. Full actual earlier middle at s-7 returns to the already-retained phase at s-6. Both tau and Q1/Q10 alternatives at s-8 remain; no H/P-at-s-8 record, earlier phase or new traversal is claimed.",execution:{lean:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
};
