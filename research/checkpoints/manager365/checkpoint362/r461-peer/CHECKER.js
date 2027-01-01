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
 eq("inventory.own",own.length,9);eq("inventory.imported",used.length,292);eq("inventory.total",all.length,301);
 eq("inventory.unique",new Set(all.map(d=>d.owner+"|"+d.qualified)).size,301);
 const fields=["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"];
 for(const d of own){const a=E.apiDecl(source,d.name,api.source.git_blob,d.kind);a.body=clean(a.body);a.declaration=clean(a.declaration);for(const f of fields)eq("fresh.own."+d.name+"."+f,a[f],d[f]);eq("fresh.own."+d.name+".literal_slice",source.slice(d.offset,d.offset+d.declaration.length),d.declaration);}
 const prior=[...pa.used_contracts,...pa.declarations];eq("inherited.parent_inventory",prior.length,292);
 for(let n=0;n<prior.length;n++)for(const f of fields)eq("inherited.exact_contract."+n+"."+f,used[n][f],prior[n][f]);
 const freshNames=["EighteenPriorEightOneSharedCutsAt","EighteenPriorEightOneFlatAt","EighteenPriorEightOneTransportAt","EighteenPriorEightEarlierAt","EighteenPriorEightOuterAt","EighteenPriorEightEntryAt","HighEighteenEntryPrecursorAt","EightEntrySystem","EighteenJointOuterData","EighteenJointCData","EighteenJointBData","ActualBInverseWindow","EightAcceptedIncoming","EightSevenOuterIncoming","Admissible","carry_bounded","folded_carry_transition","next_column_no_overflow","next_column_overflow_interior"];
 for(const name of freshNames){const d=byName(name),role=roles.get(d.owner);yes("fresh.supplier."+name+".pinned_owner",typeof role==="string");const s=get(role),a=E.apiDecl(s,d.name,d.owner,d.kind);a.body=clean(a.body);a.declaration=clean(a.declaration);for(const f of fields.slice(0,12))eq("fresh.supplier."+name+"."+f,a[f],d[f]);yes("fresh.supplier."+name+".whole_literal",s.includes(d.declaration));}
 const donor=get("PARENT_SOURCE");eq("literal_helpers.count",api.copied_private.length,5);
 for(const c of api.copied_private){const a=E.apiDecl(donor,c.name,ident(donor).git_blob);eq("literal_helpers."+c.name,byName(c.name).declaration,clean(a.declaration));}
 const blocks=P.blocks(get("PUBLIC")),full=P.blocks(get("FULL")),parent=P.blocks(get("PARENT_FULL"));
 const bodies=bs=>{const terminal=bs.filter(b=>["exact Iff.rfl","exact rfl"].includes(b.proof)).length,recursive=bs.filter(b=>b.proof.startsWith("funext ")).length,constructor=bs.filter(b=>b.proof.startsWith("constructor")).length;return[terminal+recursive+constructor,terminal,recursive,constructor];};
 eq("audit.public_inventory",[blocks.length,blocks.reduce((n,b)=>n+b.args.length,0),...bodies(blocks)],[4,72,2,2,0,0]);
 eq("audit.full_inventory",[full.length,full.reduce((n,b)=>n+b.args.length,0),...bodies(full)],[595,6580,344,338,5,1]);
 eq("audit.parent_inventory",parent.length,591);eq("audit.query_uniqueness",new Set(full.map(b=>b.query)).size,595);
 for(let n=0;n<parent.length;n++){eq("audit.inherited."+n+".whole",full[n].block,parent[n].block);eq("audit.inherited."+n+".axiom_query",full[n].query,parent[n].query);}
 const publicOwn=own.filter(d=>!d.header.startsWith("private "));eq("audit.public_contracts",publicOwn.length,4);
 for(let n=0;n<publicOwn.length;n++){const d=publicOwn[n],b=blocks[n],expectedType=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔\n  ("+d.body+")":d.type;eq("audit.fresh."+n+".query",b.query,d.qualified);eq("audit.fresh."+n+".binders",b.binders,d.binders);eq("audit.fresh."+n+".args",b.args,d.args);eq("audit.fresh."+n+".full_type_or_body",b.type,expectedType);eq("audit.fresh."+n+".proof",b.proof,d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" "));yes("audit.fresh."+n+".own_namespace",b.opens.includes(d.namespace));eq("audit.fresh."+n+".full_appended",full[591+n].block,b.block);}
 const gen=Function(get("GENERATOR"))()(I);eq("generator.public",gen.public,get("PUBLIC"));eq("generator.full",gen.full,get("FULL"));
 const inv=obj("INVERSE");eq("inverse.source.forward",inv.source.operations[0].text,source);eq("inverse.source.reverse",""+source.replace(inv.source.inverse[0].text,""),"");eq("inverse.public.forward",inv.public_audit.operations[0].text,get("PUBLIC"));eq("inverse.public.reverse",get("PUBLIC").replace(inv.public_audit.inverse[0].text,""),"");
 function apply(s,ops,label){for(let n=0;n<ops.length;n++){const op=ops[n];if(op.op==="replace_prefix"){yes(label+"."+n+".prefix",s.startsWith(op.before));s=op.after+s.slice(op.before.length);}else if(op.op==="append_exact")s+=op.text;else if(op.op==="remove_suffix_exact"){yes(label+"."+n+".suffix",s.endsWith(op.text));s=s.slice(0,-op.text.length);}else throw Error(op.op);}return s;}
 eq("inverse.full.forward",apply(get("PARENT_FULL"),inv.full_audit.operations,"forward"),get("FULL"));eq("inverse.full.reverse",apply(get("FULL"),inv.full_audit.inverse,"reverse"),get("PARENT_FULL"));
 const main=byName("seventeen_high_eighteen_prior_eight_one_zero_eta"),parentMain=byName("seventeen_high_eighteen_prior_eight_one_shared_cuts"),data=byName("SeventeenHighEighteenPriorEightOneZeroEtaData"),parentData=byName("SeventeenHighEighteenPriorEightOneSharedCutsData"),local=byName("actual_prior_eight_one_zero_eta"),record=byName("EighteenPriorEightOneZeroEtaAt");
 eq("endpoint.original17.binders",main.binders,parentMain.binders);eq("endpoint.original17.arguments",main.args,parentMain.args);eq("endpoint.original17.arity",main.arity,17);
 eq("endpoint.whole_parent_first",main.type,"("+parentMain.type+") ∧\n    SeventeenHighEighteenPriorEightOneZeroEtaData L W P J a r u v q h p g b c e f");
 eq("endpoint.quantified_guards",data.body,parentData.body.replaceAll("EighteenPriorEightOneSharedCutsAt","EighteenPriorEightOneZeroEtaAt"));
 eq("endpoint.parent_call_once",main.body.split("have retained := seventeen_high_eighteen_prior_eight_one_shared_cuts").length-1,1);
 eq("endpoint.local_call_once",main.body.split("exact actual_prior_eight_one_zero_eta").length-1,1);
 eq("local.complete_predicate",record.body,"EighteenPriorEightOneSharedCutsAt L W P J a r u v q h p g b c e f i s j ∧\n  carry a (s - 5) = 0 ∧ a (s - 6) = 6 ∧\n  carry a (L - (s - 6)) = 0 ∧ a (s - 6) ≠ 15");
 eq("local.input_arity",local.arity,20);eq("local.predicate_arity",record.arity,19);
 const split=s=>{let d=0,p=0,a=[];for(let i=0;i<s.length;i++){if("([{⟨".includes(s[i]))d++;else if(")]}⟩".includes(s[i]))d--;if(s[i]==="∧"&&d===0){a.push(s.slice(p,i).trim());p=i+1;}}a.push(s.slice(p).trim());return a;};
 const jointO=split(byName("EighteenJointOuterData").body),jointC=split(byName("EighteenJointCData").body),jointB=split(byName("EighteenJointBData").body),windowB=split(byName("ActualBInverseWindow").body);
 eq("projection.joint_outer_first",jointO[0],"EighteenJointCData L a b c s");
 eq("projection.joint_C_first",jointC[0],"EighteenJointBData L a b s");
 eq("projection.joint_B_window",jointB[1],"ActualBInverseWindow L a b (s - 2)");
 eq("projection.window_incoming",windowB[2],"EightAcceptedIncoming L a b");
 yes("projection.source_B_window",local.body.includes("have earlyB := joint.1.1.2.1"));
 yes("projection.source_B_incoming",local.body.includes("rcases earlyB.2.2.1 with ⟨ab, endB, mapB, _bHead⟩"));
 const incoming=split(byName("EightAcceptedIncoming").body);
 eq("projection.B_admissible",incoming[0],"Admissible L b");eq("projection.B_terminal",incoming[1],"carry b L = 0");eq("projection.B_full_map",incoming[2],"(∀ i, i < L → nextColumns b L i = a i)");
 const earlier=split(byName("EighteenPriorEightEarlierAt").body),outer=split(byName("EighteenPriorEightOuterAt").body);
 eq("projection.earlier_room",earlier[1],"10 ≤ s");eq("projection.outer_room",outer[4],"s + 1 < J");yes("projection.incoming_width",byName("EightSevenOuterIncoming").body.startsWith("J + 1 = L ∧"));
 yes("scope.room_before_maps",local.body.indexOf("have room : s + 1 < L")<local.body.indexOf("have deepB :="));
 for(const name of ["nextDeep","previousDeep","nextPrevious","reflectedPrevious"])yes("scope.index."+name,local.body.includes("have "+name+" :"));
 for(const token of ["have saved := old","have qTen : q (s - 6) = 10","have rDeep : r (s - 6) = 15","by_cases zero : carry a (s - 5) = 0","have epsilonOne : carry a (s - 4) = 1","have deepB := actual_ng_cell L b (s - 6)","have currentA := actual_growing_cell L a (s - 6)","folded_carry_transition a L (s - 7)","have aForcedEighteen : a (s - 7) = 18","have forbiddenB := actual_ng_cell L b (s - 7)","bDeepLow, bDeepBack","exact ⟨saved, etaZero, aSix, reflectedZero, by omega⟩"])yes("scope.true_call."+token,local.body.includes(token));
 const mask=R.maskLeanPreservingLength(source);eq("mask.length",mask.length,source.length);yes("scope.no_placeholder",!/\b(?:sorry|admit|axiom|native_decide|run_tac|unsafe|by_contra)\b/.test(mask));yes("scope.no_new_transport",!/(?:one_ten_to_existing_exit|earlier_q_one_from_before_flat)\s+W/.test(mask));
 eq("scope.direct_import",source.split("\n").filter(x=>x.startsWith("import ")),["import "+pa.module]);
 for(const [role,expected]of[["AUTHOR_COMPLETE",17],["PARENT_PEER_COMPLETE",12]]){const C=obj(role);eq("custody."+role+".members",C.members.length,expected);for(const m of C.members)eq("custody."+role+"."+m.role,ident(m.body),m.identity);}
 const peer=obj("PARENT_PEER_DECISION"),peerComplete=obj("PARENT_PEER_COMPLETE");
 yes("dependency.parent_selected",get("PARENT_PEER_DECISION").includes(ident(get("PARENT_SOURCE")).git_blob));
 yes("dependency.parent_api",get("PARENT_PEER_DECISION").includes(ident(get("PARENT_API")).git_blob));
 yes("dependency.later_join",get("PARENT_PEER_LATER_JOIN").includes(ident(get("PARENT_PEER_COMPLETE")).git_blob));
 eq("dependency.construction_pending",obj("DEPENDENCIES").parent.independent_peer,"R460_PENDING_AT_CONSTRUCTION");
 const ar=obj("AUTHOR_REPORT"),rr=obj("REVIEW_AUTHOR_REPRODUCTION");eq("author.counts",[ar.counts.checks,ar.counts.passed,ar.counts.failed],[6971,6971,0]);eq("author.reproduced",rr.byte_exact,true);eq("author.observed_hash",rr.observed_report,ident(get("AUTHOR_REPORT")));eq("author.published_hash",rr.published_report,ident(get("AUTHOR_REPORT")));
 const math=obj("REVIEW_MATH");eq("math.topic_count",math.topics.length,28);yes("math.all_source_pass",math.topics.every(x=>x.status==="PASS_SOURCE_INSPECTION"));eq("math.findings",math.findings,[]);
 const fail=checks.filter(x=>!x.pass);
 return{schema:"R461_INDEPENDENT_REPORT_V1",status:fail.length?"CHANGES_REQUESTED_OR_OBSERVER_REVIEW_REQUIRED":"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED",counts:{checks:checks.length,passed:checks.length-fail.length,failed:fail.length,inputs:M.inputs.length,new_contracts:9,fresh_supplier_interfaces:freshNames.length,inherited_exact_contracts:292,total_contracts:301,new_public_assertions:4,inherited_audit_assertions:591,full_audit_assertions:595,full_arguments:6580,complete_bodies:344,terminal_rfl_subset:338,mathematical_topics:28},checks,failures:fail,scope:"New whole source and19 actual supplier interfaces inspected; closed R460 mathematics reused through exact292-contract and591-assertion identity. Only eta1 is excluded in the retained branch; both epsilon modes and every old guard failure remain.",execution:{lean:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
};