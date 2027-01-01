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
 eq("inventory.own",own.length,9);eq("inventory.imported",used.length,337);eq("inventory.total",all.length,346);
 eq("inventory.unique",new Set(all.map(d=>d.owner+"|"+d.qualified)).size,346);
 const fields=["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"];
 for(const d of own){const a=E.apiDecl(source,d.name,api.source.git_blob,d.kind);a.body=clean(a.body);a.declaration=clean(a.declaration);for(const f of fields)eq("fresh.own."+d.name+"."+f,a[f],d[f]);eq("fresh.own."+d.name+".literal_slice",source.slice(d.offset,d.offset+d.declaration.length),d.declaration);}
 const prior=[...pa.used_contracts,...pa.declarations];eq("inherited.parent_inventory",prior.length,337);
 for(let n=0;n<prior.length;n++)for(const f of fields)eq("inherited.exact_contract."+n+"."+f,used[n][f],prior[n][f]);
 const freshNames=["EighteenPriorEightOneZeroLambdaAt","EighteenPriorEightOneTightCutAt","EighteenPriorEightOneResidualAt","EighteenPriorEightOneZeroBitsAt","EighteenPriorEightOneZeroEtaAt","EighteenPriorEightOneSharedCutsAt","EighteenPriorEightOneFlatAt","EighteenPriorEightOneTransportAt","EighteenPriorEightEarlierAt","EighteenPriorEightOuterAt","EighteenPriorEightEntryAt","HighEighteenEntryPrecursorAt","EightEntrySystem","EighteenJointOuterData","EighteenJointCData","EighteenJointBData","ActualBInverseWindow","EightAcceptedIncoming","ActualCInverseWindow","EightSevenSecondIncoming","EightSevenOuterIncoming","Admissible","carry_bounded","folded_carry_transition","next_column_no_overflow","next_column_overflow_interior"];
 for(const name of freshNames){const d=byName(name),role=roles.get(d.owner);yes("fresh.supplier."+name+".pinned_owner",typeof role==="string");const s=get(role),a=E.apiDecl(s,d.name,d.owner,d.kind);a.body=clean(a.body);a.declaration=clean(a.declaration);for(const f of fields.slice(0,12))eq("fresh.supplier."+name+"."+f,a[f],d[f]);yes("fresh.supplier."+name+".whole_literal",s.includes(d.declaration));}
 const donor=get("PARENT_SOURCE");eq("literal_helpers.count",api.copied_private.length,5);
 for(const c of api.copied_private){const a=E.apiDecl(donor,c.name,ident(donor).git_blob);eq("literal_helpers."+c.name,byName(c.name).declaration,clean(a.declaration));}
 const blocks=P.blocks(get("PUBLIC")),full=P.blocks(get("FULL")),parent=P.blocks(get("PARENT_FULL"));
 const bodies=bs=>{const terminal=bs.filter(b=>["exact Iff.rfl","exact rfl"].includes(b.proof)).length,recursive=bs.filter(b=>b.proof.startsWith("funext ")).length,constructor=bs.filter(b=>b.proof.startsWith("constructor")).length;return[terminal+recursive+constructor,terminal,recursive,constructor];};
 eq("audit.public_inventory",[blocks.length,blocks.reduce((n,b)=>n+b.args.length,0),...bodies(blocks)],[4,72,2,2,0,0]);
 eq("audit.full_inventory",[full.length,full.reduce((n,b)=>n+b.args.length,0),...bodies(full)],[615,6940,354,348,5,1]);
 eq("audit.parent_inventory",parent.length,611);eq("audit.query_uniqueness",new Set(full.map(b=>b.query)).size,615);
 for(let n=0;n<parent.length;n++){eq("audit.inherited."+n+".whole",full[n].block,parent[n].block);eq("audit.inherited."+n+".axiom_query",full[n].query,parent[n].query);}
 const publicOwn=own.filter(d=>!d.header.startsWith("private "));eq("audit.public_contracts",publicOwn.length,4);
 for(let n=0;n<publicOwn.length;n++){const d=publicOwn[n],b=blocks[n],expectedType=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔\n  ("+d.body+")":d.type;eq("audit.fresh."+n+".query",b.query,d.qualified);eq("audit.fresh."+n+".binders",b.binders,d.binders);eq("audit.fresh."+n+".args",b.args,d.args);eq("audit.fresh."+n+".full_type_or_body",b.type,expectedType);eq("audit.fresh."+n+".proof",b.proof,d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" "));yes("audit.fresh."+n+".own_namespace",b.opens.includes(d.namespace));eq("audit.fresh."+n+".full_appended",full[611+n].block,b.block);}
 const gen=Function(get("GENERATOR"))()(I);eq("generator.public",gen.public,get("PUBLIC"));eq("generator.full",gen.full,get("FULL"));
 const inv=obj("INVERSE");eq("inverse.source.forward",inv.source.operations[0].text,source);eq("inverse.source.reverse",""+source.replace(inv.source.inverse[0].text,""),"");eq("inverse.public.forward",inv.public_audit.operations[0].text,get("PUBLIC"));eq("inverse.public.reverse",get("PUBLIC").replace(inv.public_audit.inverse[0].text,""),"");
 function apply(s,ops,label){for(let n=0;n<ops.length;n++){const op=ops[n];if(op.op==="replace_prefix"){yes(label+"."+n+".prefix",s.startsWith(op.before));s=op.after+s.slice(op.before.length);}else if(op.op==="append_exact")s+=op.text;else if(op.op==="remove_suffix_exact"){yes(label+"."+n+".suffix",s.endsWith(op.text));s=s.slice(0,-op.text.length);}else throw Error(op.op);}return s;}
 eq("inverse.full.forward",apply(get("PARENT_FULL"),inv.full_audit.operations,"forward"),get("FULL"));eq("inverse.full.reverse",apply(get("FULL"),inv.full_audit.inverse,"reverse"),get("PARENT_FULL"));
 const main=byName("seventeen_high_eighteen_prior_eight_one_rho_one"),parentMain=byName("seventeen_high_eighteen_prior_eight_one_zero_lambda"),data=byName("SeventeenHighEighteenPriorEightOneRhoOneData"),parentData=byName("SeventeenHighEighteenPriorEightOneZeroLambdaData"),local=byName("actual_prior_eight_one_rho_one"),record=byName("EighteenPriorEightOneRhoOneAt");
 eq("endpoint.original17.binders",main.binders,parentMain.binders);eq("endpoint.original17.arguments",main.args,parentMain.args);eq("endpoint.original17.arity",main.arity,17);
 eq("endpoint.whole_parent_first",main.type,"("+parentMain.type+") ∧\n    SeventeenHighEighteenPriorEightOneRhoOneData L W P J a r u v q h p g b c e f");
 eq("endpoint.quantified_guards",data.body,parentData.body.replaceAll("EighteenPriorEightOneZeroLambdaAt","EighteenPriorEightOneRhoOneAt"));
 eq("endpoint.parent_call_once",main.body.split("have retained := seventeen_high_eighteen_prior_eight_one_zero_lambda").length-1,1);
 eq("endpoint.local_call_once",main.body.split("exact actual_prior_eight_one_rho_one").length-1,1);
 eq("local.input_arity",local.arity,20);eq("local.predicate_arity",record.arity,19);
 eq("local.complete_predicate",record.body,"EighteenPriorEightOneZeroLambdaAt L W P J a r u v q h p g b c e f i s j ∧\n  carry c (L - (s - 7)) = 1");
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
 const actualCalls=["have oldestF :=","have precedingFCuts :=","have oldestE :=","have oldestC :=","have oldestB :=","have oldestACuts :=","have priorA :=","have priorR :=","have actualUCuts :="];
 for(const token of actualCalls)yes("scope.room_before."+token,local.body.indexOf("have room : s + 1 < L")>=0&&local.body.indexOf("have room : s + 1 < L")<local.body.indexOf(token));
 for(const[name,type]of[["nextPrevious","s - 7 + 1 = s - 6"],["previousPrevious","(s - 7) - 1 = s - 8"],["nextOldest","s - 8 + 1 = s - 7"],["previousOldest","(s - 8) - 1 = s - 9"],["priorFRef","J - 1 - (s - 9) = J - (s - 8)"],["priorARef","L - 1 - (s - 8) = L - (s - 7)"]])yes("scope.index."+name,local.body.includes("have "+name+" : "+type+" := by omega"));
 for(const token of ["have saved := old","rcases old with ⟨tightData, lambdaZero, betaOne⟩","have residual := tightData.1","have eta := zeroBits.1","have shared := eta.1","have flat := shared.1","have transported := flat.1","have qTen : q (s - 6) = 10 := transported.2.1","have earlier := transported.1","have outer := earlier.1","have entry := outer.2.1","rcases entry with","have system := precursor.1"])yes("scope.actual_projection."+token,local.body.includes(token));
 const residual=split(byName("EighteenPriorEightOneResidualAt").body),tight=split(byName("EighteenPriorEightOneTightCutAt").body),zeroLambda=split(byName("EighteenPriorEightOneZeroLambdaAt").body);
 eq("scope.tight.parent",tight[0],"EighteenPriorEightOneResidualAt L W P J a r u v q h p g b c e f i s j");eq("scope.tight.actual_bits",tight[1],"carry a (s - 6) + carry b (L - (s - 7)) = 1");
 eq("scope.zero_lambda.parent",zeroLambda[0],"EighteenPriorEightOneTightCutAt L W P J a r u v q h p g b c e f i s j");eq("scope.zero_lambda.cuts",zeroLambda.slice(1),["carry a (s - 6) = 0","carry b (L - (s - 7)) = 1"]);
 eq("scope.residual_fields",residual.length,34);
 for(const[n,t]of[[1,"12 ≤ s"],[13,"carry c (L - (s - 7)) ≤ 1"],[14,"carry a (s - 6) + carry b (L - (s - 7)) ≤ 1"],[15,"1 ≤ carry b (L - (s - 7)) + carry c (L - (s - 7))"],[16,"a (s - 7) = 9 + 9 * carry a (s - 6)"],[17,"carry a (L - (s - 7)) = carry a (s - 6)"],[18,"(carry a (s - 6) = 0 → carry a (s - 7) = 0)"],[20,"carry b (s - 7) = carry a (s - 6)"],[22,"carry c (s - 7) = carry b (L - (s - 7))"],[24,"carry e (s - 7) + carry c (L - (s - 7)) = 1"],[25,"carry e (L - (s - 7)) = 0"],[29,"carry f (s - 7) ≤ 1"],[33,"carry f (J - (s - 8)) = carry f (s - 7)"]])eq("scope.parent_field."+n,residual[n],t);
 const tr=split(byName("EighteenPriorEightOneTransportAt").body),entry=split(byName("EighteenPriorEightEntryAt").body);
 eq("scope.Q10.exact",tr[1],"q (s - 6) = 10");
 const deep=entry[entry.length-1];for(const token of ["q (s - 6) = 1 ∧ r (s - 6) = 14","q (s - 6) = 10 ∧ r (s - 6) = 15","carry r (s - 6) = 1 ∧ carry r (W - (s - 6)) = 1","carry u (s - 6) = 0 ∧ carry u (W - (s - 6)) = 1"])yes("scope.real_deep_case."+token,deep.includes(token));
 for(const token of ["rcases deepModes with one | tenCase","rcases one with ⟨qOne, _rest⟩","exact ⟨rLow, rBack, uLow⟩","rcases deepCuts with ⟨rDeepLow, rDeepBack, uDeepLow⟩"])yes("scope.correlated_selection."+token,local.body.includes(token));
 for(const token of ["by_cases one : carry c (L - (s - 7)) = 1","have rhoZero : carry c (L - (s - 7)) = 0","have aPreviousNine : a (s - 7) = 9","have aPreviousBackZero : carry a (L - (s - 7)) = 0","aPreviousLowZero lambdaZero","have bPreviousLowZero : carry b (s - 7) = 0","have cPreviousLowOne : carry c (s - 7) = 1","have ePreviousLowOne : carry e (s - 7) = 1","have fOldestTwo : f (s - 8) = 2 + 9 * carry f (s - 7)"])yes("scope.rho_zero."+token,local.body.includes(token));
 const maps=["actual_growing_cell J f (s - 8) af endF","folded_carry_transition f J (s - 9)","actual_ng_cell L e (s - 8) ae endE","actual_ng_cell L c (s - 8) ac endC","actual_ng_cell L b (s - 8) ab endB","folded_carry_transition a L (s - 8)","actual_growing_cell L a (s - 7) aa endA","actual_ng_cell W r (s - 7) ar endR","folded_carry_transition u W (s - 7)"];
 for(const token of maps)yes("scope.actual_map."+token,local.body.includes(token));
 for(const token of ["fOldestTwo, fOldestBack] at oldestF","rw [priorFRef, fOldestBack] at precedingFCuts","have priorFBack := precedingFCuts.2","have priorFCap := af.2.2.1 (s - 9)","ePreviousLowOne, ePreviousBack] at oldestE","cPreviousLowOne, rhoZero] at oldestC","bPreviousLowZero, betaOne] at oldestB","rw [nextOldest, priorARef, aPreviousBackZero] at oldestACuts","have aOldestBack := oldestACuts.2","aPreviousNine, aOldestNine, lambdaZero, aPreviousLowZero',","aPreviousBackZero, aOldestBackZero] at priorA","nextPrevious, rDeepLow, rDeepBack] at priorR","rw [nextPrevious, uDeepLow] at actualUCuts","have actualUOrdinary := actualUCuts.1"])yes("scope.shared_equation."+token,local.body.includes(token));
 const deductions=[["eOldestUpper","e (s - 8) ≤ 12"],["cOldestLower","9 ≤ c (s - 8)"],["eOldestNine","e (s - 8) = 9"],["eOldestLowOne","carry e (s - 8) = 1"],["eOldestBackZero","carry e (L - (s - 8)) = 0"],["cOldestNine","c (s - 8) = 9"],["cOldestLowOne","carry c (s - 8) = 1"],["cOldestBackZero","carry c (L - (s - 8)) = 0"],["bOldestNine","b (s - 8) = 9"],["bOldestLowZero","carry b (s - 8) = 0"],["bOldestBackOne","carry b (L - (s - 8)) = 1"],["aOldestNine","a (s - 8) = 9"],["aOldestBackZero","carry a (L - (s - 8)) = 0"],["rPreviousEighteen","r (s - 7) = 18"],["uPreviousLower","17 ≤ u (s - 7)"]];
 for(const[name,type]of deductions)yes("scope.correlated_deduction."+name,local.body.includes("have "+name+" : "+type+" := by omega"));
 yes("scope.no_off_nine_assumption",!/(?:cell_inverse|quotient_pair_off_nine)/.test(local.body));
 yes("scope.parent_final_constructor",local.body.endsWith("exact ⟨saved, rhoOne⟩"));
 const supply=obj("SUPPLY");eq("scope.full_supplied_predicate",supply.predicate.whole_body,record.body);eq("scope.supply_fields",supply.predicate.outer_fields,split(record.body));eq("scope.surviving_mode",supply.remaining_modes.map(x=>[x.lambda,x.beta,x.rho,x.A,x.B,x.C,x.E]),[[0,1,1,9,9,14,7]]);
 eq("scope.deep_supplied_cuts",supply.deep_actual_ports,{R:[1,1],U_ordinary:0,index:"s-6"});
 for(const token of ["intro k hk exited before i data","intro count positive bounded walk eighteen","precursorSupply regularNine uOutZero vOutOne nextVFourteen kappa","priorSupply bHigh aFirst bFirst aLast cLow","have earlier := prior.2 eightValue","have sameCuts := earlier.2 qTen hNine","i (i + 2 * count) (3 + k) sameCuts"])yes("scope.endpoint_same_supply."+token,main.body.includes(token));
 const sym=obj("SYMBOLIC"),canonical=x=>Object.fromEntries(Object.keys(x).filter(k=>x[k]!==0).sort().map(k=>[k,x[k]]));eq("symbolic.equation_count",sym.equations.length,6);
 for(const e of sym.equations){const sum={};for(const terms of e.inputs)for(const[k,v]of Object.entries(terms))sum[k]=(sum[k]||0)+v;eq("symbolic.independent_sum."+e.name,canonical(sum),canonical(e.expected));eq("symbolic.preserved_actual."+e.name,canonical(e.actual),canonical(sum));}
 for(const role of ["SOURCE","PUBLIC","FULL"]){const b=get(role),option=b.indexOf("set_option autoImplicit false"),first=role==="SOURCE"?b.indexOf("\nprivate def "):b.search(/^example\b/m);yes("visibility."+role+".explicit_autoImplicit_false",option>=0);yes("visibility."+role+".option_before_assertions",option<first&&first>=0);}
 eq("scope.private_helpers_only",own.filter(d=>d.header.startsWith("private ")).map(d=>d.name),["Cell","actual_ng_cell","GCell","actual_growing_eq","actual_growing_cell"]);
 const mask=R.maskLeanPreservingLength(source);eq("mask.length",mask.length,source.length);yes("scope.no_placeholder",!/\b(?:sorry|admit|axiom|native_decide|run_tac|unsafe|by_contra)\b/.test(mask));yes("scope.no_new_transport",!/(?:one_ten_to_existing_exit|earlier_q_one_from_before_flat)\s+W/.test(mask));
 eq("scope.direct_import",source.split("\n").filter(x=>x.startsWith("import ")),["import "+pa.module]);
 for(const [role,expected]of[["AUTHOR_COMPLETE",18],["PARENT_PEER_COMPLETE",11]]){const C=obj(role);eq("custody."+role+".members",C.members.length,expected);for(const m of C.members)eq("custody."+role+"."+m.role,ident(m.body),m.identity);}
 const peer=obj("PARENT_PEER_DECISION"),peerComplete=obj("PARENT_PEER_COMPLETE");
 yes("dependency.parent_selected",get("PARENT_PEER_DECISION").includes(ident(get("PARENT_SOURCE")).git_blob));
 yes("dependency.parent_api",get("PARENT_PEER_DECISION").includes(ident(get("PARENT_API")).git_blob));
 eq("dependency.construction_pending",obj("DEPENDENCIES").parent.independent_peer,"R465_QUEUED_AT_CONSTRUCTION");
 const ar=obj("AUTHOR_REPORT"),rr=obj("REVIEW_AUTHOR_REPRODUCTION");eq("author.counts",[ar.counts.checks,ar.counts.passed,ar.counts.failed],[8511,8511,0]);eq("author.reproduced",rr.byte_exact,true);eq("author.observed_hash",rr.observed_report,ident(get("AUTHOR_REPORT")));eq("author.published_hash",rr.published_report,ident(get("AUTHOR_REPORT")));eq("author.memoized_wrapper",rr.transparent_hash_cache.wrapper,ident(get("REPLAY_WRAPPER")));eq("author.checker_bytes_unchanged",rr.transparent_hash_cache.checker_text_unchanged,true);eq("author.input_bytes_unchanged",rr.transparent_hash_cache.input_bytes_unchanged,true);eq("author.all_assertions_executed",rr.transparent_hash_cache.all_assertions_executed,true);eq("author.hash_call_accounting",rr.transparent_hash_cache.stats.hash_computations+rr.transparent_hash_cache.stats.cache_hits,rr.transparent_hash_cache.stats.hash_calls);
 const math=obj("REVIEW_MATH");eq("math.topic_count",math.topics.length,36);yes("math.all_source_pass",math.topics.every(x=>x.status==="PASS_SOURCE_INSPECTION"));eq("math.findings",math.findings,[]);for(const t of math.topics)yes("math.exact_span."+t.topic,byName(t.declaration).declaration.includes(t.needle));
 eq("dependency.closed_peer_decision",peer.decision,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
 const dependency=obj("REVIEW_DEPENDENCY"),pr=obj("PARENT_PEER_RECEIPT");
 eq("dependency.current_complete",dependency.closed_peer.complete,ident(get("PARENT_PEER_COMPLETE")));
 eq("dependency.current_decision",dependency.closed_peer.decision,ident(get("PARENT_PEER_DECISION")));
 eq("dependency.current_receipt",dependency.closed_peer.receipt,ident(get("PARENT_PEER_RECEIPT")));
 eq("dependency.receipt_complete",pr.complete,ident(get("PARENT_PEER_COMPLETE")));
 eq("dependency.receipt_decision",pr.decision,ident(get("PARENT_PEER_DECISION")));
 eq("dependency.peer_members",dependency.members,obj("PARENT_PEER_COMPLETE").members.map(m=>({role:m.role,identity:m.identity})));
 eq("source.selected_native",api.execution.native,0);
 const construction=obj("REVIEW_CHECKER_CONSTRUCTION");let rebuilt=get("BASE_REVIEW_CHECKER");
 eq("checker.base_identity",construction.source_checker,ident(rebuilt));
 for(let n=0;n<construction.spans.length;n++){const op=construction.spans[n];eq("checker.forward_span."+n,rebuilt.slice(op.offset,op.offset+op.before.length),op.before);rebuilt=rebuilt.slice(0,op.offset)+op.after+rebuilt.slice(op.offset+op.before.length);}
 eq("checker.selected_identity",ident(rebuilt),construction.selected_checker);
 let reversed=rebuilt;for(let n=construction.spans.length-1;n>=0;n--){const op=construction.spans[n];eq("checker.inverse_span."+n,reversed.slice(op.offset,op.offset+op.after.length),op.after);reversed=reversed.slice(0,op.offset)+op.before+reversed.slice(op.offset+op.after.length);}eq("checker.inverse_exact",reversed,get("BASE_REVIEW_CHECKER"));
 const fail=checks.filter(x=>!x.pass);
 return{schema:"R466_INDEPENDENT_REPORT_V1",status:fail.length?"CHANGES_REQUESTED_OR_OBSERVER_REVIEW_REQUIRED":"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED",counts:{checks:checks.length,passed:checks.length-fail.length,failed:fail.length,inputs:M.inputs.length,new_contracts:9,fresh_supplier_interfaces:freshNames.length,inherited_exact_contracts:337,total_contracts:346,new_public_assertions:4,inherited_audit_assertions:611,full_audit_assertions:615,full_arguments:6940,complete_bodies:354,terminal_rfl_subset:348,mathematical_topics:36},checks,failures:fail,scope:"New whole source and26 actual supplier interfaces inspected; closed R465 mathematics reused through exact337-contract and611-assertion identity. Only actual rho0 is excluded under every retained guard. Actual lambda0/beta1/rho1 with both delta modes remains; no native authority.",execution:{lean:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
};