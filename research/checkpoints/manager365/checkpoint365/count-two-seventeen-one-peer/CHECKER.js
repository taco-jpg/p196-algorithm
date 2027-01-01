"use strict";
return function review(I,M){
 const get=k=>{if(typeof I[k]!=="string")throw Error("Missing "+k);return I[k];},obj=k=>JSON.parse(get(k));
 const Z=obj("REVIEW_HELPERS"),H=Function(Z.H)(),R=Function(Z.R+";return {maskLeanPreservingLength};")(),E=Function(Z.R+"\n"+Z.E+"\nscanLean=maskLeanPreservingLength;return {apiDecl,binderArgs};")(),P=Function(get("HELPERS"))().P;
 const clean=s=>s===null?null:s.slice(0,R.maskLeanPreservingLength(s).trimEnd().length).trimEnd(),norm=s=>s.replace(/\s+/g," ").trim();
 const checks=[],eq=(id,a,b)=>{const pass=JSON.stringify(a)===JSON.stringify(b);checks.push(pass?{id,pass}:{id,pass,actual:a,expected:b});},yes=(id,v)=>eq(id,!!v,true);
 const hc=new Map(),ident=s=>{if(!hc.has(s))hc.set(s,H.ident(s));return hc.get(s);};
 const A=obj("API"),PA=obj("PARENT_API"),own=A.declarations,used=A.used_contracts,source=get("SOURCE"),one=(xs,p,n)=>{const ds=xs.filter(p);if(ds.length!==1)throw Error(n+":"+ds.length);return ds[0];};
 const ownN=n=>one(own,d=>d.name===n,n),usedN=n=>one(used,d=>d.name===n,n);
 for(const x of M.inputs){const id=ident(get(x.role));for(const f of ["bytes","sha256","git_blob"])eq("identity."+x.role+"."+f,id[f],x.identity[f]);}
 for(const[k,role]of[["source","SOURCE"],["public","PUBLIC"],["full","FULL"],["generator","GENERATOR"]])eq("selection."+k,A[k],ident(get(role)));
 eq("counts",[own.length,used.length,new Set([...own,...used].map(d=>d.owner+"|"+d.qualified)).size,new Set([...own,...used].map(d=>d.owner)).size],[6,38,44,18]);
 const fields=["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"];
 for(const d of own){const p=E.apiDecl(source,d.name,A.source.git_blob,d.kind);p.body=clean(p.body);p.declaration=clean(p.declaration);for(const f of fields)eq("own."+d.name+"."+f,p[f],d[f]);eq("own."+d.name+".literal",source.slice(d.offset,d.offset+d.declaration.length),d.declaration);}
 const prior=[...PA.declarations,...PA.used_contracts];eq("parent.contracts",prior.length,38);
 for(let n=0;n<prior.length;n++)for(const f of fields)eq("inherited."+n+"."+f,used[n][f],prior[n][f]);
 const ownerRoles=new Map(M.inputs.map(x=>[x.identity.git_blob,x.role]));
 const fresh=["earlier_q_one_backward_one_requires_seventeen","earlier_q_one_backward_phase","EarlierQOnePreviousHistoryAt","HighNineU11EarlierQOneAt","EarlierQOneActualPorts","EarlierQOneBackwardBoundaryAt","EightEntrySystem","Admissible","carry_bounded","folded_carry_transition","next_column_no_overflow","next_column_overflow_interior"];
 for(const n of fresh){const d=usedN(n),role=ownerRoles.get(d.owner);yes("supplier."+n+".pinned_owner",typeof role==="string");const s=get(role),p=E.apiDecl(s,n,d.owner,d.kind);p.body=clean(p.body);p.declaration=clean(p.declaration);for(const f of fields)eq("supplier."+n+"."+f,p[f],d[f]);eq("supplier."+n+".literal",s.slice(d.offset,d.offset+d.declaration.length),d.declaration);}
 const V=obj("INVERSE");
 for(const d of own.slice(0,3)){const p=E.apiDecl(get("PARENT_SOURCE"),d.name,ident(get("PARENT_SOURCE")).git_blob,d.kind);eq("literal_helper."+d.name,d.declaration,clean(p.declaration));const v=one(V.private_helper_copies,x=>x.name===d.name,d.name);eq("literal_helper."+d.name+".owner",v.owner,ident(get("PARENT_SOURCE")).git_blob);eq("literal_helper."+d.name+".identity",v.identity,ident(d.declaration));}
 const local=ownN("actual_earlier_seventeen_one_previous_physical"),main=ownN("earlier_q_one_backward_seventeen_one_previous_physical"),leaf=ownN("EarlierSeventeenOnePreviousPhysicalAt"),parent=usedN("earlier_q_one_backward_one_requires_seventeen");
 eq("local.arity",local.arity,18);eq("leaf.arity",leaf.arity,12);eq("local.result",local.type,leaf.name+" L W P a r u v q h p g w");
 eq("local.last_supplied_args",local.args.slice(-6),["w","system","lower","room","history","phase","qSeventeen"].slice(1));
 const steps=[
 "have retainedHistory := history","have retainedPhase := phase","have qOne := phase.2.1",
 "rcases histories with eightOne | eightTen | seventeenOne | seventeenTen",
 "have eight := eightOne.1","have eight := eightTen.1","have ten := seventeenTen.2.1",
 "exact ⟨ul, vl, vb, rl, av⟩","have previous : w - 2 - 1 = w - 3 := by omega",
 "have eNext : w - 3 + 1 = w - 2 := by omega","have ePrevious : w - 3 - 1 = w - 4 := by omega",
 "have tNext : w - 4 + 1 = w - 3 := by omega","rcases shapes with low | high",
 "rcases low with ⟨_h, _p, _hl, _hb, _pl, _pb, prior⟩",
 "rcases high with ⟨_h, _p, _hl, _hb, _pl, _pb, _flat, prior⟩",
 "actual_ng_cell W r (w - 3) ar endR (by omega)","actual_ng_cell W u (w - 3) au endU (by omega)",
 "actual_ng_cell W v (w - 3) av endV (by omega)",
 "rw [eNext, mapR (w - 3) (by omega), rLow, rBack] at rCell",
 "rw [eNext, mapU (w - 3) (by omega), uLow, uBack] at uCell",
 "rw [eNext, mapV (w - 3) (by omega), vLow, vBack] at vCell",
 "have rBackE : carry r (W - (w - 3)) = 0 := by omega",
 "have uBackE : carry u (W - (w - 3)) = 1 := by omega",
 "have vBackE : carry v (W - (w - 3)) = 1 := by omega",
 "have rRange : 7 ≤ r (w - 3) ∧ r (w - 3) ≤ 9 := by omega",
 "rcases qModes with three | twelve | eight | seventeen <;> omega",
 "actual_growing_eq L a (w - 3) aa endA (by omega) (by omega)",
 "rw [eNext, ePrevious, mapA (w - 3) (by omega), aValue, aBack] at aEq",
 "folded_carry_transition a L (w - 4) (by omega) aa.2.2.2.1",
 "have backIndex : L - 1 - (w - 4) = L - (w - 3) := by omega",
 "rw [tNext, backIndex, aBack] at aPrior","have aTCap := aa.2.2.1 (w - 4) (by omega)",
 "have aTBit := carry_bounded a L aa.2.2.1 (w - 4) (by omega)",
 "have aEBit := carry_bounded a L aa.2.2.1 (w - 3) (by omega)",
 "have aOrd := aPrior.1","have aRef := aPrior.2",
 "have sameBit : carry a (L - (w - 4)) = carry a (w - 3) := by omega",
 "have balance : a (w - 4) + 2 = r (w - 3) + 9 * carry a (w - 3) := by omega",
 "have notNine : a (w - 4) ≠ 9 := by omega",
 "exact ⟨retainedHistory, retainedPhase, qSeventeen,\n    rBackE, uBackE, vBackE, joint, sameBit, balance, notNine⟩"];
 for(let n=0;n<steps.length;n++)yes("actual.proof_step."+n,local.body.includes(steps[n]));
 const split=s=>{let depth=0,start=0,out=[];for(let i=0;i<s.length;i++){if("([{⟨".includes(s[i]))depth++;else if(")]}⟩".includes(s[i]))depth--;if(!depth&&s[i]==="∧"){out.push(s.slice(start,i).trim());start=i+1;}}out.push(s.slice(start).trim());return out;};
 const hist=split(usedN("EarlierQOnePreviousHistoryAt").body),phase=split(usedN("HighNineU11EarlierQOneAt").body),ports=split(usedN("EarlierQOneActualPorts").body),boundary=split(usedN("EarlierQOneBackwardBoundaryAt").body),lf=split(leaf.body);
 eq("history.field_count",hist.length,10);
 eq("history.common_cuts",hist.slice(5,9),["carry u (W - (w - 2)) = 1","carry r (W - (w - 2)) = 0","carry a (w - 2) ≤ 1","carry a (L - (w - 3)) = carry a (w - 2)"]);
 for(const t of ["q (w - 1) = 17 ∧ q (w - 2) = 1","carry u (w - 2) = 1 ∧ carry v (w - 2) = 1","carry v (W - (w - 2)) = 1 ∧ carry r (w - 2) = 0","a (w - 3) = 2 + 9 * carry a (w - 2)"])yes("history.actual17_1."+t,hist[9].includes(t));
 eq("phase.top_fields",phase.length,7);eq("phase.qOne",phase[1],"q w = 1");
 for(const t of ["h w = 4 ∧ p w = 9","q (w - 1) = 3 ∨ q (w - 1) = 12","h w = 9 ∧ p w = 9","FlatNineAt P h p g w","q (w - 1) = 8 ∨ q (w - 1) = 17"])yes("phase.kept."+t,phase[6].includes(t));
 eq("leaf.top_fields",lf.length,10);
 eq("leaf.retained_first",lf.slice(0,3),["EarlierQOnePreviousHistoryAt L W P a r u v q h p g w","HighNineU11EarlierQOneAt W P q h p g (w - 2)","q (w - 1) = 17"]);
 eq("leaf.reflected",lf.slice(3,6),["carry r (W - (w - 3)) = 0","carry u (W - (w - 3)) = 1","carry v (W - (w - 3)) = 1"]);
 const rows=[[3,7,15,11,1,0,0],[12,8,17,15,1,0,1],[8,8,16,13,0,0,1],[17,9,18,18,0,1,0]];
 for(const[q,r,u,v,cr,cu,cv]of rows){const s="q (w - 3) = "+q+" ∧ r (w - 3) = "+r+" ∧ u (w - 3) = "+u+" ∧ v (w - 3) = "+v+" ∧ carry r (w - 3) = "+cr+" ∧ carry u (w - 3) = "+cu+" ∧ carry v (w - 3) = "+cv;yes("leaf.joint."+q,norm(lf[6]).includes(s));yes("local.joint."+q,norm(local.body).includes(s));}
 eq("leaf.previous_A",lf.slice(7),["carry a (L - (w - 4)) = carry a (w - 3)","a (w - 4) + 2 = r (w - 3) + 9 * carry a (w - 3)","a (w - 4) ≠ 9"]);
 eq("actual.room",ports[1],"w < L");eq("boundary.lower",boundary[0],"7 ≤ w");
 eq("original20.binders",main.binders,parent.binders);eq("original20.arguments",main.args,parent.args);eq("original20.arity",main.arity,20);
 eq("original20.whole_parent_first",norm(main.type),norm("("+parent.type+") ∧ (q (4 + n - 2) = 1 → "+leaf.name+" L W P a r u v q h p g (4 + n))"));
 eq("original20.parent_once",main.body.split("have retained := earlier_q_one_backward_one_requires_seventeen").length-1,1);
 eq("original20.local_once",main.body.split("exact actual_earlier_seventeen_one_previous_physical").length-1,1);
 for(const t of ["L W P a r u v q h p g k n system before inside qOne qEight flat actual","refine ⟨retained, ?_⟩","intro earlierOne","have base := retained.1","system base.1.2.1 actual.2.1 base.1.1.2","(base.2 earlierOne) (retained.2 earlierOne)"])yes("original20.actual_join."+t,main.body.includes(t));
 eq("original20.no_new_before",(main.body.match(/\bbefore\s*\(/g)||[]).length,0);
 eq("construction.source",V.source,ident(source));eq("creation.forward",V.creation.forward,{offset:0,before:"",after:source});eq("creation.inverse",V.creation.inverse,{offset:0,before:source,after:""});
 eq("construction.parent_header",V.original20_parent,parent.header);eq("construction.selected_header",V.selected_endpoint,main.header);
 const G=obj("GENERATOR"),pubOwn=own.filter(d=>!d.header.startsWith("private ")),old=P.assertionBlocks(get("PARENT_FULL")),pub=P.assertionBlocks(get("PUBLIC")),full=P.assertionBlocks(get("FULL"));
 eq("generator.public",G.public_prefix+G.examples.map(x=>x.text).join("\n\n")+"\n\n"+G.queries.join("\n")+"\n",get("PUBLIC"));
 eq("generator.full",G.full_prefix+get("PARENT_FULL")+G.full_suffix,get("FULL"));
 eq("audit.assertions",[old.length,pub.length,full.length],[472,3,475]);
 for(let n=0;n<old.length;n++)eq("audit.inherited_literal."+n,full[n],old[n]);
 for(let n=0;n<pubOwn.length;n++){const d=pubOwn[n],b=P.publicExample(d);eq("audit.public."+n,pub[n],b);eq("audit.full."+n,full[472+n],b);eq("audit.query."+n,G.queries[n],"#print axioms "+d.qualified);yes("audit.public_namespace."+n,G.public_prefix.includes("open "+d.namespace));yes("audit.full_namespace."+n,G.full_suffix.indexOf("open "+d.namespace)>=0&&G.full_suffix.indexOf("open "+d.namespace)<G.full_suffix.indexOf("example"));}
 function parseBlock(b){const m=R.maskLeanPreservingLength(b);let depth=0,at=-1;for(let i=0;i<m.length-1;i++){if("([{".includes(m[i]))depth++;else if(")]}".includes(m[i]))depth--;else if(!depth&&m.slice(i,i+2)===":="){at=i;break;}}if(at<0)throw Error("audit assignment");const head=b.slice(0,at).trim(),rest=head.replace(/^example\s*/,""),colon=P.topColon(rest);return{args:E.binderArgs(rest.slice(0,colon).trim()),proof:clean(b.slice(at+2).trim().replace(/^by\s*/,""))};}
 const parsed=full.map(parseBlock),terminal=parsed.filter(x=>["exact rfl","exact Iff.rfl"].includes(x.proof)).length,recursive=parsed.filter(x=>x.proof.startsWith("funext ")).length,constructor=parsed.filter(x=>x.proof.startsWith("constructor")).length;
 eq("audit.full_inventory",[full.length,parsed.reduce((n,x)=>n+x.args.length,0),terminal+recursive+constructor,terminal,recursive,constructor],[475,4904,269,263,5,1]);
 eq("audit.public_inventory",[pub.length,pub.map(parseBlock).reduce((n,x)=>n+x.args.length,0),pub.map(parseBlock).filter(x=>["exact rfl","exact Iff.rfl"].includes(x.proof)).length],[3,50,1]);
 const queries=s=>[...s.matchAll(/^#print axioms\s+([^\s]+)\s*$/gm)].map(m=>m[1]);
 eq("audit.full_query_sequence",queries(get("FULL")),[...queries(get("PARENT_FULL")),...queries(get("PUBLIC"))]);
 eq("audit.query_counts",[queries(source).length,queries(get("PUBLIC")).length,queries(get("FULL")).length,new Set(queries(get("FULL"))).size],[3,3,475,475]);
 eq("audit.source_own_queries",queries(source),pubOwn.map(d=>d.qualified));
 for(const role of ["SOURCE","PUBLIC","FULL"]){const t=get(role),m=R.maskLeanPreservingLength(t);eq("mask."+role,m.length,t.length);yes("scope."+role+".autoImplicit",/^set_option autoImplicit false$/m.test(m));yes("scope."+role+".async",/^set_option Elab\.async false$/m.test(m));yes("scope."+role+".no_placeholder",!/\b(?:sorry|admit|axiom|native_decide|unsafe|by_contra|run_tac)\b/.test(m));}
 eq("scope.direct_import",source.split("\n").filter(x=>x.startsWith("import ")),["import P196."+PA.module]);
 yes("scope.no_phase_cast",!/\b(?:OneTenPhaseAt|earlier_q_one_actual_ports|h_four_departure_transport)\b/.test(local.declaration));
 eq("scope.execution",A.execution,{native:0,lean:0,host:0,provider:0,ref:0,enumeration:0});
 const D=obj("PARENT_PEER"),dep=obj("REVIEW_DEPENDENCY");
 for(const[k,role]of[["source","PARENT_SOURCE"],["api","PARENT_API"],["full","PARENT_FULL"]])eq("dependency.selected."+k,D.selected[k],ident(get(role)));
 eq("dependency.closed",D.decision,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");eq("dependency.complete",dep.complete,ident(get("PARENT_PEER_COMPLETE")));eq("dependency.receipt",dep.receipt,ident(get("PARENT_PEER_RECEIPT")));
 for(const[role,count]of[["AUTHOR_COMPLETE",13],["PARENT_PEER_COMPLETE",10]]){const c=obj(role);eq("custody."+role+".count",c.members.length,count);for(let n=0;n<c.members.length;n++)eq("custody."+role+"."+n,ident(c.members[n].body),c.members[n].identity);}
 const receipt=obj("AUTHOR_RECEIPT"),carrier=obj("AUTHOR_COMPLETE");eq("custody.receipt_complete",receipt.complete,ident(get("AUTHOR_COMPLETE")));eq("custody.receipt_members",receipt.members,carrier.members.map(({path,identity})=>({path,identity})));
 const ar=obj("AUTHOR_REPORT"),replay=obj("REVIEW_AUTHOR_REPRODUCTION");eq("author.counts",[ar.total,ar.passed,ar.failures.length],[687,687,0]);eq("author.replay_exact",replay.byte_exact,true);eq("author.replayed_hash",replay.observed_report,ident(get("AUTHOR_REPORT")));
 const math=obj("REVIEW_MATH");eq("math.source",math.source,A.source);eq("math.topics",math.topics.length,24);eq("math.findings",math.finding,[]);eq("math.common_reflected",math.common_reflected,[0,1,1]);
 for(const t of math.topics){eq("math."+t.topic+".status",t.status,"PASS_SOURCE_INSPECTION");yes("math."+t.topic+".exact_span",ownN(t.declaration).declaration.includes(t.needle));}
 const failures=checks.filter(x=>!x.pass);
 return{schema:"EARLIER_SEVENTEEN_ONE_INDEPENDENT_REPORT_V1",status:failures.length?"SOURCE_OR_OBSERVER_FINDING":"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED",counts:{checks:checks.length,passed:checks.length-failures.length,failed:failures.length,inputs:M.inputs.length,new_contracts:6,fresh_actual_interfaces:fresh.length,inherited_complete_contracts:38,total_contracts:44,owners:18,inherited_assertions:472,new_public_assertions:3,full_assertions:475,full_arguments:4904,complete_bodies:269,terminal_subset:263,mathematical_topics:24},checks,failures,scope:"Whole3e0/original20 retained first; Q3/Q12/Q8/Q17 four correlated actual modes and the same A quotient identity. No branch exclusion, new original17 attachment, recurrence or occurrence claim.",execution:{lean:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
};