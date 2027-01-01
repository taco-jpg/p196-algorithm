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
 eq("selection.source",A.source,ident(source));eq("selection.public",A.public,ident(get("PUBLIC")));eq("selection.full",A.full,ident(get("FULL")));
 eq("counts",[own.length,used.length,new Set([...own,...used].map(d=>d.owner+"|"+d.qualified)).size],[6,32,38]);
 const fields=["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"];
 for(const d of own){const p=E.apiDecl(source,d.name,A.source.git_blob,d.kind);p.body=clean(p.body);p.declaration=clean(p.declaration);for(const f of fields)eq("own."+d.name+"."+f,p[f],d[f]);eq("own."+d.name+".literal",source.slice(d.offset,d.offset+d.declaration.length),d.declaration);}
 const prior=[...PA.declarations,...PA.used_contracts];eq("parent.contracts",prior.length,32);
 for(let n=0;n<prior.length;n++)for(const f of fields)eq("inherited."+n+"."+f,used[n][f],prior[n][f]);
 const ownerRoles=new Map(M.inputs.map(x=>[x.identity.git_blob,x.role]));
 const fresh=["earlier_q_one_backward_phase","EarlierQOnePreviousHistoryAt","EarlierQOneActualPorts","EarlierQOneBackwardBoundaryAt","EightEntrySystem","Admissible","carry_bounded","folded_carry_transition","next_column_no_overflow","next_column_overflow_interior"];
 for(const n of fresh){const d=usedN(n),role=ownerRoles.get(d.owner);yes("supplier."+n+".pinned_owner",typeof role==="string");const s=get(role),p=E.apiDecl(s,n,d.owner,d.kind);p.body=clean(p.body);p.declaration=clean(p.declaration);for(const f of fields.slice(0,12))eq("supplier."+n+"."+f,p[f],d[f]);yes("supplier."+n+".whole",s.includes(d.declaration));}
 for(const d of own.slice(0,3)){const p=E.apiDecl(get("HELPER_SOURCE"),d.name,ident(get("HELPER_SOURCE")).git_blob,d.kind);eq("literal_helper."+d.name,d.declaration,clean(p.declaration));}
 const core=ownN("actual_five_cut_high_predecessor"),local=ownN("earlier_eight_one_impossible"),main=ownN("earlier_q_one_backward_one_requires_seventeen"),parent=usedN("earlier_q_one_backward_phase");
 eq("core.arity",core.arity,20);eq("core.five_inlets",core.args.slice(-5),["rLow","rBack","uLow","uBack","vLow"]);
 eq("core.result",core.type,"9 ≤ v (n - 1) ∧ 14 ≤ u (n - 1) ∧ 17 ≤ r (n - 1)");
 yes("core.no_phase_premise",!/\b(?:FlatNineAt|OneTenPhaseAt|HighNineU11EarlierQOneAt)\b/.test(core.binders));
 for(const token of ["have previousNext : n - 1 + 1 = n","carry_bounded v W av.2.2.1 (n - 1)","folded_carry_transition v W (n - 1)","rw [previousNext, vLow] at vPreviousQuot","actual_ng_cell W u (n - 1) au endU","rw [previousNext, mapU (n - 1) (by omega), uLow, uBack]","actual_ng_cell W r (n - 1) ar endR","rw [previousNext, mapR (n - 1) (by omega), rLow, rBack]","have vNine : 9 ≤ v (n - 1)","have uFourteen : 14 ≤ u (n - 1)"])yes("core.actual_step."+token,core.body.includes(token));
 eq("local.arity",local.arity,18);eq("local.result",local.type,"False");
 eq("local.core_once",local.body.split("have high := actual_five_cut_high_predecessor").length-1,1);
 for(const token of ["rLow rBack uLow uBack vLow","have previous : w - 2 - 1 = w - 3","have rHigh : 17 ≤ r (w - 3)","have eNext : w - 3 + 1 = w - 2","have ePrevious : w - 3 - 1 = w - 4","have tNext : w - 4 + 1 = w - 3","actual_growing_eq L a (w - 3) aa endA","mapA (w - 3) (by omega), aValue, aBack","folded_carry_transition a L (w - 4)","have reflectedIndex : L - 1 - (w - 4) = L - (w - 3)","rw [tNext, reflectedIndex, aBack] at earlierQuot","have earlierOrdinary := earlierQuot.1","have earlierReflected := earlierQuot.2","have rSmall : r (w - 3) ≤ 10"])yes("local.actual_step."+token,local.body.includes(token));
 for(const token of ["rcases modes with first | second | third | fourth","have qTen := second.2.1","have qSeventeen := third.1","have qSeventeen := fourth.1"])yes("local.cases."+token,local.body.includes(token));
 const split=s=>{let depth=0,start=0,out=[];for(let i=0;i<s.length;i++){if("([{⟨".includes(s[i]))depth++;else if(")]}⟩".includes(s[i]))depth--;if(!depth&&s[i]==="∧"){out.push(s.slice(start,i).trim());start=i+1;}}out.push(s.slice(start).trim());return out;};
 const hist=split(usedN("EarlierQOnePreviousHistoryAt").body),ports=split(usedN("EarlierQOneActualPorts").body),boundary=split(usedN("EarlierQOneBackwardBoundaryAt").body);
 eq("history.field_count",hist.length,10);eq("history.U_back",hist[5],"carry u (W - (w - 2)) = 1");eq("history.R_back",hist[6],"carry r (W - (w - 2)) = 0");eq("history.A_bound",hist[7],"carry a (w - 2) ≤ 1");eq("history.A_reflected",hist[8],"carry a (L - (w - 3)) = carry a (w - 2)");
 for(const token of ["q (w - 1) = 8 ∧ q (w - 2) = 1","carry u (w - 2) = 1 ∧ carry v (w - 2) = 1","carry v (W - (w - 2)) = 0 ∧ carry r (w - 2) = 1","a (w - 3) = 9 * carry a (w - 2)"])yes("history.actual_first_mode."+token,hist[9].includes(token));
 eq("actual.room",ports[1],"w < L");eq("boundary.lower",boundary[0],"7 ≤ w");
 eq("original20.binders",main.binders,parent.binders);eq("original20.arguments",main.args,parent.args);eq("original20.arity",main.arity,20);
 eq("original20.whole_parent_first",norm(main.type),norm("("+parent.type+") ∧ (q (4 + n - 2) = 1 → q (4 + n - 1) = 17)"));
 eq("original20.parent_once",main.body.split("have retained := earlier_q_one_backward_phase").length-1,1);
 eq("original20.local_once",main.body.split("False.elim (earlier_eight_one_impossible").length-1,1);
 for(const token of ["have lower : 7 ≤ 4 + n := retained.1.2.1","retained.1.1.2","using retained.1.1.1.1.2.2","system lower actual.2.1","history eighth earlierQOne"])yes("original20.projection."+token,main.body.includes(token));
 const V=obj("INVERSE"),v=V.visibility_history,op=v.span,first=get("FIRST_SOURCE");
 eq("visibility.before_identity",ident(first),v.before);eq("visibility.after_identity",ident(source),v.after);eq("visibility.exact_before",first.slice(op.offset,op.offset+op.before.length),op.before);eq("visibility.forward",first.slice(0,op.offset)+op.after+first.slice(op.offset+op.before.length),source);eq("visibility.inverse",source.slice(0,op.offset)+op.before+source.slice(op.offset+op.after.length),first);
 eq("visibility.only_change",[op.before,op.after],["private theorem earlier_eight_one_impossible\n","theorem earlier_eight_one_impossible\n"]);
 const firstDecl=E.apiDecl(first,local.name,v.before.git_blob,local.kind);for(const f of ["binders","type","args","arity"])eq("visibility.interface."+f,firstDecl[f],local[f]);eq("visibility.proof_literal",clean(firstDecl.body),local.body);
 eq("creation.forward",V.creation.forward,{offset:0,before:"",after:source});eq("creation.inverse",V.creation.inverse,{offset:0,before:source,after:""});
 const G=obj("GENERATOR"),publicOwn=own.filter(d=>!d.header.startsWith("private ")),old=P.assertionBlocks(get("PARENT_FULL")),pub=P.assertionBlocks(get("PUBLIC")),full=P.assertionBlocks(get("FULL"));
 eq("generator.public",G.public_prefix+G.examples.map(x=>x.text).join("\n\n")+"\n\n"+G.queries.join("\n")+"\n",get("PUBLIC"));eq("generator.full",G.full_prefix+get("PARENT_FULL")+G.full_suffix,get("FULL"));
 eq("audit.assertion_counts",[old.length,pub.length,full.length],[469,3,472]);
 for(let n=0;n<old.length;n++)eq("audit.parent_literal."+n,full[n],old[n]);
 for(let n=0;n<publicOwn.length;n++){const d=publicOwn[n],expected=P.publicExample(d);eq("audit.public."+n,pub[n],expected);eq("audit.full."+n,full[469+n],expected);eq("audit.own_query."+n,G.queries[n],"#print axioms "+d.qualified);yes("audit.public_namespace."+n,G.public_prefix.includes("open "+d.namespace));yes("audit.full_namespace."+n,G.full_suffix.indexOf("open "+d.namespace)<G.full_suffix.indexOf("example"));}
 function parseBlock(b){const m=R.maskLeanPreservingLength(b);let depth=0,at=-1;for(let i=0;i<m.length-1;i++){if("([{".includes(m[i]))depth++;else if(")]}".includes(m[i]))depth--;else if(!depth&&m.slice(i,i+2)===":="){at=i;break;}}if(at<0)throw Error("audit assignment");const head=b.slice(0,at).trim(),rest=head.replace(/^example\s*/,"");const colon=P.topColon(rest),binders=rest.slice(0,colon).trim(),proof=clean(b.slice(at+2).trim().replace(/^by\s*/,""));return{args:E.binderArgs(binders),proof};}
 const parsed=full.map(parseBlock),terminal=parsed.filter(x=>["exact rfl","exact Iff.rfl"].includes(x.proof)).length,recursive=parsed.filter(x=>x.proof.startsWith("funext ")).length,constructor=parsed.filter(x=>x.proof.startsWith("constructor")).length;
 eq("audit.full_inventory",[full.length,parsed.reduce((n,x)=>n+x.args.length,0),terminal+recursive+constructor,terminal,recursive,constructor],[472,4854,268,262,5,1]);
 eq("audit.public_arguments",pub.map(parseBlock).reduce((n,x)=>n+x.args.length,0),58);
 const queries=s=>[...s.matchAll(/^#print axioms\s+([^\s]+)\s*$/gm)].map(m=>m[1]);
 eq("audit.axiom_query_count",[queries(get("PUBLIC")).length,queries(get("FULL")).length],[3,472]);eq("audit.axiom_unique",new Set(queries(get("FULL"))).size,472);
 for(const role of ["SOURCE","PUBLIC","FULL"]){const t=get(role),m=R.maskLeanPreservingLength(t);eq("mask."+role,m.length,t.length);yes("scope."+role+".autoImplicit",/^set_option autoImplicit false$/m.test(m));yes("scope."+role+".async",/^set_option Elab\.async false$/m.test(m));yes("scope."+role+".no_placeholder",!/\b(?:sorry|admit|axiom|native_decide|unsafe|by_contra|run_tac)\b/.test(m));}
 eq("scope.import",source.split("\n").filter(x=>x.startsWith("import ")),["import P196."+PA.module]);
 yes("scope.no_new_transport",!/\b(?:h_four_departure_transport|earlier_q_one_actual_ports|earlier_q_one_from_before_flat)\b/.test(own.map(x=>x.body).join("\n")));
 eq("scope.surviving_modes",A.scope.surviving_modes,[[8,10],[17,1],[17,10]]);
 const D=obj("PARENT_PEER");for(const [k,r]of [["source","PARENT_SOURCE"],["api","PARENT_API"],["full","PARENT_FULL"]])eq("dependency.selected."+k,D.selected[k],ident(get(r)));eq("dependency.closed",D.decision,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
 for(const[role,count]of[["AUTHOR_COMPLETE",14],["PARENT_PEER_COMPLETE",13]]){const c=obj(role);eq("custody."+role+".count",c.members.length,count);for(let n=0;n<c.members.length;n++)eq("custody."+role+"."+n,ident(c.members[n].body),c.members[n].identity);}
 const deps=obj("REVIEW_DEPENDENCY");eq("dependency.peer_complete",deps.complete,ident(get("PARENT_PEER_COMPLETE")));eq("dependency.peer_receipt",deps.receipt,ident(get("PARENT_PEER_RECEIPT")));
 const ar=obj("AUTHOR_REPORT"),replay=obj("REVIEW_AUTHOR_REPRODUCTION");eq("author.report_counts",[ar.total,ar.passed,ar.failures.length],[687,687,0]);eq("author.replay",replay.byte_exact,true);eq("author.replayed_hash",replay.observed_report,ident(get("AUTHOR_REPORT")));
 const math=obj("REVIEW_MATH");eq("math.topics",math.topics.length,18);yes("math.all_pass",math.topics.every(t=>t.status==="PASS_SOURCE_INSPECTION"));eq("math.findings",math.findings,[]);
 const fail=checks.filter(x=>!x.pass);
 return{schema:"COUNT_TWO_EIGHT_ONE_INDEPENDENT_REPORT_V1",status:fail.length?"SOURCE_OR_OBSERVER_FINDING":"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED",counts:{checks:checks.length,passed:checks.length-fail.length,failed:fail.length,inputs:M.inputs.length,new_contracts:6,fresh_actual_interfaces:fresh.length,inherited_complete_contracts:32,total_contracts:38,new_public_assertions:3,inherited_assertions:469,full_assertions:472,full_arguments:4854,complete_bodies:268,terminal_subset:262,mathematical_topics:18},checks,failures:fail,scope:"Only Q(previous)=8/Q(earlier)=1 is newly excluded; whole original20 and the other three modes retained. Original17 attachment is separate. Source-only, no native authority.",execution:{lean:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
};