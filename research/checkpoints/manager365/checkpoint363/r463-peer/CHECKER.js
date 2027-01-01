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
 eq("inventory.own",own.length,9);eq("inventory.imported",used.length,310);eq("inventory.total",all.length,319);
 eq("inventory.unique",new Set(all.map(d=>d.owner+"|"+d.qualified)).size,319);
 const fields=["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"];
 for(const d of own){const a=E.apiDecl(source,d.name,api.source.git_blob,d.kind);a.body=clean(a.body);a.declaration=clean(a.declaration);for(const f of fields)eq("fresh.own."+d.name+"."+f,a[f],d[f]);eq("fresh.own."+d.name+".literal_slice",source.slice(d.offset,d.offset+d.declaration.length),d.declaration);}
 const prior=[...pa.used_contracts,...pa.declarations];eq("inherited.parent_inventory",prior.length,310);
 for(let n=0;n<prior.length;n++)for(const f of fields)eq("inherited.exact_contract."+n+"."+f,used[n][f],prior[n][f]);
 const freshNames=["EighteenPriorEightOneZeroBitsAt","EighteenPriorEightOneZeroEtaAt","EighteenPriorEightOneSharedCutsAt","EighteenPriorEightOneFlatAt","EighteenPriorEightOneTransportAt","EighteenPriorEightEarlierAt","EighteenPriorEightOuterAt","EighteenPriorEightEntryAt","HighEighteenEntryPrecursorAt","EightEntrySystem","EighteenJointOuterData","EighteenJointCData","EighteenJointBData","ActualBInverseWindow","EightAcceptedIncoming","ActualCInverseWindow","EightSevenSecondIncoming","EightSevenOuterIncoming","Admissible","carry_bounded","folded_carry_transition","next_column_no_overflow","next_column_overflow_interior"];
 for(const name of freshNames){const d=byName(name),role=roles.get(d.owner);yes("fresh.supplier."+name+".pinned_owner",typeof role==="string");const s=get(role),a=E.apiDecl(s,d.name,d.owner,d.kind);a.body=clean(a.body);a.declaration=clean(a.declaration);for(const f of fields.slice(0,12))eq("fresh.supplier."+name+"."+f,a[f],d[f]);yes("fresh.supplier."+name+".whole_literal",s.includes(d.declaration));}
 const donor=get("PARENT_SOURCE");eq("literal_helpers.count",api.copied_private.length,5);
 for(const c of api.copied_private){const a=E.apiDecl(donor,c.name,ident(donor).git_blob);eq("literal_helpers."+c.name,byName(c.name).declaration,clean(a.declaration));}
 const blocks=P.blocks(get("PUBLIC")),full=P.blocks(get("FULL")),parent=P.blocks(get("PARENT_FULL"));
 const bodies=bs=>{const terminal=bs.filter(b=>["exact Iff.rfl","exact rfl"].includes(b.proof)).length,recursive=bs.filter(b=>b.proof.startsWith("funext ")).length,constructor=bs.filter(b=>b.proof.startsWith("constructor")).length;return[terminal+recursive+constructor,terminal,recursive,constructor];};
 eq("audit.public_inventory",[blocks.length,blocks.reduce((n,b)=>n+b.args.length,0),...bodies(blocks)],[4,72,2,2,0,0]);
 eq("audit.full_inventory",[full.length,full.reduce((n,b)=>n+b.args.length,0),...bodies(full)],[603,6724,348,342,5,1]);
 eq("audit.parent_inventory",parent.length,599);eq("audit.query_uniqueness",new Set(full.map(b=>b.query)).size,603);
 for(let n=0;n<parent.length;n++){eq("audit.inherited."+n+".whole",full[n].block,parent[n].block);eq("audit.inherited."+n+".axiom_query",full[n].query,parent[n].query);}
 const publicOwn=own.filter(d=>!d.header.startsWith("private "));eq("audit.public_contracts",publicOwn.length,4);
 for(let n=0;n<publicOwn.length;n++){const d=publicOwn[n],b=blocks[n],expectedType=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔\n  ("+d.body+")":d.type;eq("audit.fresh."+n+".query",b.query,d.qualified);eq("audit.fresh."+n+".binders",b.binders,d.binders);eq("audit.fresh."+n+".args",b.args,d.args);eq("audit.fresh."+n+".full_type_or_body",b.type,expectedType);eq("audit.fresh."+n+".proof",b.proof,d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" "));yes("audit.fresh."+n+".own_namespace",b.opens.includes(d.namespace));eq("audit.fresh."+n+".full_appended",full[599+n].block,b.block);}
 const gen=Function(get("GENERATOR"))()(I);eq("generator.public",gen.public,get("PUBLIC"));eq("generator.full",gen.full,get("FULL"));
 const inv=obj("INVERSE");eq("inverse.source.forward",inv.source.operations[0].text,source);eq("inverse.source.reverse",""+source.replace(inv.source.inverse[0].text,""),"");eq("inverse.public.forward",inv.public_audit.operations[0].text,get("PUBLIC"));eq("inverse.public.reverse",get("PUBLIC").replace(inv.public_audit.inverse[0].text,""),"");
 function apply(s,ops,label){for(let n=0;n<ops.length;n++){const op=ops[n];if(op.op==="replace_prefix"){yes(label+"."+n+".prefix",s.startsWith(op.before));s=op.after+s.slice(op.before.length);}else if(op.op==="append_exact")s+=op.text;else if(op.op==="remove_suffix_exact"){yes(label+"."+n+".suffix",s.endsWith(op.text));s=s.slice(0,-op.text.length);}else throw Error(op.op);}return s;}
 eq("inverse.full.forward",apply(get("PARENT_FULL"),inv.full_audit.operations,"forward"),get("FULL"));eq("inverse.full.reverse",apply(get("FULL"),inv.full_audit.inverse,"reverse"),get("PARENT_FULL"));
 const main=byName("seventeen_high_eighteen_prior_eight_one_residual"),parentMain=byName("seventeen_high_eighteen_prior_eight_one_zero_bits"),data=byName("SeventeenHighEighteenPriorEightOneResidualData"),parentData=byName("SeventeenHighEighteenPriorEightOneZeroBitsData"),local=byName("actual_prior_eight_one_residual"),record=byName("EighteenPriorEightOneResidualAt");
 eq("endpoint.original17.binders",main.binders,parentMain.binders);eq("endpoint.original17.arguments",main.args,parentMain.args);eq("endpoint.original17.arity",main.arity,17);
 eq("endpoint.whole_parent_first",main.type,"("+parentMain.type+") ∧\n    SeventeenHighEighteenPriorEightOneResidualData L W P J a r u v q h p g b c e f");
 eq("endpoint.quantified_guards",data.body,parentData.body.replaceAll("EighteenPriorEightOneZeroBitsAt","EighteenPriorEightOneResidualAt"));
 eq("endpoint.parent_call_once",main.body.split("have retained := seventeen_high_eighteen_prior_eight_one_zero_bits").length-1,1);
 eq("endpoint.local_call_once",main.body.split("exact actual_prior_eight_one_residual").length-1,1);
 eq("local.input_arity",local.arity,20);eq("local.predicate_arity",record.arity,19);
 const split=s=>{let d=0,p=0,a=[];for(let i=0;i<s.length;i++){if("([{⟨".includes(s[i]))d++;else if(")]}⟩".includes(s[i]))d--;if(s[i]==="∧"&&d===0){a.push(s.slice(p,i).trim());p=i+1;}}a.push(s.slice(p).trim());return a;};
 const jointO=split(byName("EighteenJointOuterData").body),jointC=split(byName("EighteenJointCData").body),jointB=split(byName("EighteenJointBData").body),windowB=split(byName("ActualBInverseWindow").body),windowC=split(byName("ActualCInverseWindow").body);
 eq("projection.joint_outer_first",jointO[0],"EighteenJointCData L a b c s");
 eq("projection.joint_C_first",jointC[0],"EighteenJointBData L a b s");
 eq("projection.joint_B_window",jointB[1],"ActualBInverseWindow L a b (s - 2)");
 eq("projection.window_B_incoming",windowB[2],"EightAcceptedIncoming L a b");
 eq("projection.joint_C_window",jointC[1],"ActualCInverseWindow L b c (s - 2)");
 eq("projection.window_C_incoming",windowC[2],"EightSevenSecondIncoming L b c");
 yes("projection.source_B_window",local.body.includes("have earlyB := joint.1.1.2.1"));
 yes("projection.source_C_window",local.body.includes("have earlyC := joint.1.2.1"));
 yes("projection.source_B_incoming",local.body.includes("rcases earlyB.2.2.1 with ⟨ab, endB, mapB, _bHead⟩"));
 yes("projection.source_C_incoming",local.body.includes("rcases earlyC.2.2.1 with ⟨ac, endC, mapC, _cHead⟩"));
 const incomingB=split(byName("EightAcceptedIncoming").body),incomingC=split(byName("EightSevenSecondIncoming").body),incomingEF=split(byName("EightSevenOuterIncoming").body);
 eq("projection.B_admissible",incomingB[0],"Admissible L b");eq("projection.B_terminal",incomingB[1],"carry b L = 0");eq("projection.B_full_map",incomingB[2],"(∀ i, i < L → nextColumns b L i = a i)");
 eq("projection.C_admissible",incomingC[0],"Admissible L c");eq("projection.C_terminal",incomingC[1],"carry c L = 0");eq("projection.C_full_map",incomingC[2],"(∀ i, i < L → nextColumns c L i = b i)");
 eq("projection.EF_width",incomingEF[0],"J + 1 = L");eq("projection.E_admissible",incomingEF[1],"Admissible L e");eq("projection.E_terminal",incomingEF[2],"carry e L = 0");eq("projection.E_full_map",incomingEF[3],"(∀ i, i < L → nextColumns e L i = c i)");
 eq("projection.F_admissible",incomingEF[8],"Admissible J f");eq("projection.F_terminal",incomingEF[9],"carry f J = 1");eq("projection.F_full_map",incomingEF[10],"(∀ i, i < L → nextColumns f J i = e i)");
 const earlier=split(byName("EighteenPriorEightEarlierAt").body),outer=split(byName("EighteenPriorEightOuterAt").body);
 eq("projection.earlier_room",earlier[1],"10 ≤ s");eq("projection.outer_room",outer[4],"s + 1 < J");
 const actualCalls=["have deepB :=","have deepC :=","have deepE :=","have currentA :=","have previousACuts :=","have priorB :=","have priorC :=","have priorE :=","have deepF :=","have previousFCuts :=","have priorF :=","have oldestFCuts :="];
 for(const token of actualCalls)yes("scope.room_before."+token,local.body.indexOf("have room : s + 1 < L")>=0&&local.body.indexOf("have room : s + 1 < L")<local.body.indexOf(token));
 const identities=[
 ["nextDeep","s - 6 + 1 = s - 5"],["previousDeep","(s - 6) - 1 = s - 7"],
 ["nextPrevious","s - 7 + 1 = s - 6"],["nextOldest","s - 8 + 1 = s - 7"],
 ["previousPrevious","(s - 7) - 1 = s - 8"],
 ["aRefPrevious","L - 1 - (s - 7) = L - (s - 6)"],
 ["fRefPrevious","J - 1 - (s - 7) = J - (s - 6)"],
 ["fRefOldest","J - 1 - (s - 8) = J - (s - 7)"]];
 for(const [name,type]of identities)yes("scope.index."+name,local.body.includes("have "+name+" : "+type+" := by omega"));
 for(const token of ["have saved := old","have qTen : q (s - 6) = 10 := transported.2.1","have rDeep : r (s - 6) = 15","rcases deepModes with one | tenCase","rcases eta with ⟨shared, etaZero, aDeepSix, deepRefZero, _notFifteen⟩","rcases outerModes with nine | eighteen","have previousOuter :"])yes("scope.actual_case."+token,local.body.includes(token));
 const mapTokens=["actual_ng_cell L b (s - 6) ab endB","actual_ng_cell L c (s - 6) ac endC","actual_ng_cell L e (s - 6) ae endE","actual_growing_cell L a (s - 6) aa endA","folded_carry_transition a L (s - 7)","actual_ng_cell L b (s - 7) ab endB","actual_ng_cell L c (s - 7) ac endC","actual_ng_cell L e (s - 7) ae endE","actual_growing_cell J f (s - 6) af endF","folded_carry_transition f J (s - 7)","actual_growing_cell J f (s - 7) af endF","folded_carry_transition f J (s - 8)"];
 for(const token of mapTokens)yes("scope.actual_map."+token,local.body.includes(token));
 const profiles=[["bDeepThirteen","b (s - 6) = 13"],["bDeepLow","carry b (s - 6) = 0"],["bDeepBack","carry b (L - (s - 6)) = 1"],["cDeepSix","c (s - 6) = 6"],["cDeepLow","carry c (s - 6) = 1"],["cDeepBack","carry c (L - (s - 6)) = 0"],["eDeepThree","e (s - 6) = 3"],["eDeepLow","carry e (s - 6) = 0"],["eDeepBack","carry e (L - (s - 6)) = 0"]];
 for(const [name,type]of profiles)yes("scope.correlated_profile."+name,local.body.includes("have "+name+" : "+type+" := by omega"));
 const fieldsExpected=[
 "a (s - 7) = 9 + 9 * carry a (s - 6)",
 "carry a (L - (s - 7)) = carry a (s - 6)",
 "(carry a (s - 6) = 0 → carry a (s - 7) = 0)",
 "carry b (s - 7) = carry a (s - 6)",
 "carry a (s - 6) + carry b (L - (s - 7)) ≤ 1",
 "carry c (s - 7) = carry b (L - (s - 7))",
 "1 ≤ carry b (L - (s - 7)) + carry c (L - (s - 7))",
 "carry e (s - 7) + carry c (L - (s - 7)) = 1",
 "carry e (L - (s - 7)) = 0",
 "f (s - 7) = 2 + 9 * carry f (s - 6)",
 "carry f (J - (s - 7)) = carry f (s - 6)",
 "carry f (J - (s - 8)) = carry f (s - 7)"
 ];
 for(const x of fieldsExpected){yes("profile.body."+x,record.body.includes(x));yes("profile.proof."+x,local.body.includes(x));}
 for(const x of ["rw [nextPrevious, aRefPrevious, deepRefZero] at previousACuts","rw [nextPrevious, fRefPrevious, fEarlierBack] at previousFCuts","rw [nextOldest, fRefOldest, fPreviousBack] at oldestFCuts","have oldestFLow := oldestFCuts.1","have oldestFBack := oldestFCuts.2","have oldestFCap := af.2.2.1 (s - 8)","f (s - 8) + 2 = e (s - 7) + 9 * carry f (s - 7)"])yes("scope.true_previous_quotient."+x,local.body.includes(x));
 eq("local.field_count",split(record.body).length,34);
 eq("local.whole_parent",split(record.body)[0],"EighteenPriorEightOneZeroBitsAt L W P J a r u v q h p g b c e f i s j");
 eq("local.intrinsic_room",split(record.body)[1],"12 ≤ s");
 for(const x of ["have eLower : 4 ≤ e (s - 7)","have eUpper : e (s - 7) ≤ 7","have previousNotEight : f (s - 7) ≠ 8","have oldestNotEight : f (s - 8) ≠ 8","have small : s = 10 ∨ s = 11","have atThree : s - 7 = 3","have atThree : s - 8 = 3"])yes("scope.intrinsic_bound."+x,local.body.includes(x));
 eq("scope.F3_uses",local.body.split("exact fThree").length-1,2);
 eq("scope.F3_supplier",incomingEF.at(-1),"f 3 = 8");
 yes("scope.bound_not_circular",local.body.indexOf("have twelve : 12 ≤ s")>local.body.indexOf("have oldestFCuts :="));
 yes("scope.full_final_constructor",local.body.includes("exact ⟨saved, twelve,")&&local.body.endsWith("fOldestValue, fOldestBack⟩"));
 const supply=obj("SUPPLY");eq("scope.full_supplied_predicate",supply.predicate.whole_body,record.body);eq("scope.supply_fields",supply.predicate.outer_fields,split(record.body));
 eq("scope.four_modes",supply.necessary_modes.map(x=>[x.lambda,x.beta,x.rho,x.A,x.B,x.C,x.E]),[[0,0,1,9,4,12,6],[0,1,0,9,9,9,4],[0,1,1,9,9,14,7],[1,0,1,18,8,14,7]]);
 for(const role of ["SOURCE","PUBLIC","FULL"]){const b=get(role),option=b.indexOf("set_option autoImplicit false"),first=role==="SOURCE"?b.indexOf("\nprivate def "):b.search(/^example\b/m);yes("visibility."+role+".explicit_autoImplicit_false",option>=0);yes("visibility."+role+".option_before_assertions",option<first&&first>=0);}
 eq("scope.private_helpers_only",own.filter(d=>d.header.startsWith("private ")).map(d=>d.name),["Cell","actual_ng_cell","GCell","actual_growing_eq","actual_growing_cell"]);
 const mask=R.maskLeanPreservingLength(source);eq("mask.length",mask.length,source.length);yes("scope.no_placeholder",!/\b(?:sorry|admit|axiom|native_decide|run_tac|unsafe|by_contra)\b/.test(mask));yes("scope.no_new_transport",!/(?:one_ten_to_existing_exit|earlier_q_one_from_before_flat)\s+W/.test(mask));
 eq("scope.direct_import",source.split("\n").filter(x=>x.startsWith("import ")),["import "+pa.module]);
 for(const [role,expected]of[["AUTHOR_COMPLETE",18],["PARENT_PEER_COMPLETE",11]]){const C=obj(role);eq("custody."+role+".members",C.members.length,expected);for(const m of C.members)eq("custody."+role+"."+m.role,ident(m.body),m.identity);}
 const peer=obj("PARENT_PEER_DECISION"),peerComplete=obj("PARENT_PEER_COMPLETE");
 yes("dependency.parent_selected",get("PARENT_PEER_DECISION").includes(ident(get("PARENT_SOURCE")).git_blob));
 yes("dependency.parent_api",get("PARENT_PEER_DECISION").includes(ident(get("PARENT_API")).git_blob));
 yes("dependency.later_join",get("PARENT_PEER_LATER_JOIN").includes(ident(get("PARENT_PEER_COMPLETE")).git_blob));
 eq("dependency.construction_pending",obj("DEPENDENCIES").parent.independent_peer,"R462_REVIEW_ACTIVE_AT_CONSTRUCTION");
 const ar=obj("AUTHOR_REPORT"),rr=obj("REVIEW_AUTHOR_REPRODUCTION");eq("author.counts",[ar.counts.checks,ar.counts.passed,ar.counts.failed],[7699,7699,0]);eq("author.reproduced",rr.byte_exact,true);eq("author.observed_hash",rr.observed_report,ident(get("AUTHOR_REPORT")));eq("author.published_hash",rr.published_report,ident(get("AUTHOR_REPORT")));
 const math=obj("REVIEW_MATH");eq("math.topic_count",math.topics.length,32);yes("math.all_source_pass",math.topics.every(x=>x.status==="PASS_SOURCE_INSPECTION"));eq("math.findings",math.findings,[]);
 const dependency=obj("REVIEW_DEPENDENCY"),pr=obj("PARENT_PEER_RECEIPT");
 eq("dependency.current_complete",dependency.closed_peer.complete,ident(get("PARENT_PEER_COMPLETE")));
 eq("dependency.current_decision",dependency.closed_peer.decision,ident(get("PARENT_PEER_DECISION")));
 eq("dependency.current_receipt",dependency.closed_peer.receipt,ident(get("PARENT_PEER_RECEIPT")));
 eq("dependency.receipt_complete",pr.complete,ident(get("PARENT_PEER_COMPLETE")));
 eq("dependency.receipt_decision",pr.decision,ident(get("PARENT_PEER_DECISION")));
 eq("dependency.additive_join",dependency.author_additive,ident(get("PARENT_PEER_LATER_JOIN")));
 eq("source.selected_native",api.execution.native,0);
 const construction=obj("REVIEW_CHECKER_CONSTRUCTION");let rebuilt=get("BASE_REVIEW_CHECKER");
 eq("checker.base_identity",construction.source_checker,ident(rebuilt));
 for(let n=0;n<construction.spans.length;n++){const op=construction.spans[n];eq("checker.forward_span."+n,rebuilt.slice(op.offset,op.offset+op.before.length),op.before);rebuilt=rebuilt.slice(0,op.offset)+op.after+rebuilt.slice(op.offset+op.before.length);}
 eq("checker.selected_identity",ident(rebuilt),construction.selected_checker);
 let reversed=rebuilt;for(let n=construction.spans.length-1;n>=0;n--){const op=construction.spans[n];eq("checker.inverse_span."+n,reversed.slice(op.offset,op.offset+op.after.length),op.after);reversed=reversed.slice(0,op.offset)+op.before+reversed.slice(op.offset+op.after.length);}eq("checker.inverse_exact",reversed,get("BASE_REVIEW_CHECKER"));
 const fail=checks.filter(x=>!x.pass);
 return{schema:"R463_INDEPENDENT_REPORT_V1",status:fail.length?"CHANGES_REQUESTED_OR_OBSERVER_REVIEW_REQUIRED":"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED",counts:{checks:checks.length,passed:checks.length-fail.length,failed:fail.length,inputs:M.inputs.length,new_contracts:9,fresh_supplier_interfaces:freshNames.length,inherited_exact_contracts:310,total_contracts:319,new_public_assertions:4,inherited_audit_assertions:599,full_audit_assertions:603,full_arguments:6724,complete_bodies:348,terminal_rfl_subset:342,mathematical_topics:32},checks,failures:fail,scope:"New whole source and23 actual supplier interfaces inspected; closed R462 mathematics reused through exact310-contract and599-assertion identity. Four correlated actual carry profiles and intrinsic12<=s are retained; no new branch exclusion or native authority is claimed.",execution:{lean:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
};