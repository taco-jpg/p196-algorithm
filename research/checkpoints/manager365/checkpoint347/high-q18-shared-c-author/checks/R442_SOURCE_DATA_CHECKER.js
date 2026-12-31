return function(I,M){
"use strict";
const Z=JSON.parse(I.HELPERS),H=Function(Z.H)(),E=Function(Z.E+";return {apiDecl,binderArgs};")(),R=Function(Z.R+";return {maskLeanPreservingLength,topBoundary};")(),P=Function(I.PARSER)();
const A=JSON.parse(I.API),V=JSON.parse(I.INVERSE),S=JSON.parse(I.SUPPLY),G=JSON.parse(I.ARGUMENT),C=JSON.parse(I.SYMBOLIC),checks=[];
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),clean=s=>s.slice(0,R.maskLeanPreservingLength(s).trimEnd().length).trimEnd(),norm=s=>R.maskLeanPreservingLength(s).replace(/\s+/g," ").trim();
function check(id,ok,detail){checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});}
function same(id,a,b){check(id,eq(a,b),eq(a,b)?undefined:{actual:a,expected:b});}
for(const row of M.inputs){const x=H.ident(I[row.role]);for(const key of ["bytes","sha256","git_blob"])same("input."+row.role+"."+key,x[key],row.identity[key]);}
const sourceBySHA=new Map(M.inputs.map(row=>[row.identity.git_blob,I[row.role]]));
const names=[...I.SOURCE.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z_][A-Za-z0-9_']*)/gm)].map(m=>m[1]);
same("own.names",names,A.declarations.map(d=>d.name));
for(const d of [...A.declarations,...A.used_contracts]){
 const owner=sourceBySHA.get(d.owner);check("owner.exists."+d.qualified,typeof owner==="string");if(typeof owner!=="string")continue;
 const x=E.apiDecl(owner,d.name,d.owner);x.body=clean(x.body);x.declaration=clean(x.declaration);
 for(const key of ["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration"])same("declaration."+d.qualified+"."+key,x[key],d[key]);
}


const required=(label,value)=>{if(value===undefined||value===null)throw Error("MISSING_REQUIRED_METADATA: "+label);return value;};
const own=n=>required("API.declarations."+n,A.declarations.find(d=>d.name===n)),used=n=>required("API.used_contracts."+n,A.used_contracts.find(d=>d.name===n));
const main=own("seventeen_high_eighteen_shared_c"),parent=A.original17_parent,publicDecls=A.declarations.filter(d=>!d.header.startsWith("private "));
const pub=P.blocks(I.PUBLIC),full=P.blocks(I.FULL),prior=P.blocks(I.PARENT_FULL);
const inv=bs=>[bs.length,bs.reduce((n,b)=>n+b.args.length,0),bs.filter(b=>/^(?:exact Iff\.rfl|exact rfl|funext\b|constructor\b)/.test(b.proof)).length];
same("inventory.public",inv(pub),[5,53,4]);same("inventory.full",inv(full),[513,5315,298]);same("inventory.parent",inv(prior),[508,5262,294]);
same("inventory.public.metadata",A.counts.public,inv(pub));same("inventory.full.metadata",A.counts.full,inv(full));same("inventory.parent.metadata",A.counts.parent,inv(prior));
same("api.used.count",A.used_contracts.length,129);same("api.own.count",A.declarations.length,14);same("api.private_copies.count",A.copied_private.length,4);
same("full.query.uniqueness",new Set(full.map(b=>b.query)).size,513);
for(let i=0;i<prior.length;i++){same("parent.query."+i,full[i].query,prior[i].query);same("parent.block."+i,full[i].block,prior[i].block);}
for(let i=0;i<pub.length;i++){const d=publicDecls[i],b=pub[i],tail=full[prior.length+i];
 same("public.query."+d.name,b.query,d.qualified);same("public.binders."+d.name,norm(b.binders),norm(d.binders));same("public.args."+d.name,b.args,d.args);same("full.new."+d.name,tail.block,b.block);
 if(d.kind==="theorem"){same("public.type."+d.name,norm(b.type),norm(d.type));same("public.application."+d.name,clean(b.proof),"exact "+d.qualified+" "+d.args.join(" "));}
 else{same("public.body."+d.name,norm(b.type),norm(d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")"));same("public.rfl."+d.name,clean(b.proof),"exact Iff.rfl");}
 check("public.namespace."+d.name,I.PUBLIC.includes("open "+d.namespace+"\n"));check("full.namespace."+d.name,I.FULL.includes("open "+d.namespace+"\n"));
}
const generated=Function(I.GENERATOR)()({SOURCE:I.SOURCE,HELPERS:I.HELPERS,PARSER:I.PARSER,PARENT_FULL:I.PARENT_FULL});
same("generator.public",generated.PUBLIC,I.PUBLIC);same("generator.full",generated.FULL,I.FULL);same("generator.no_merge",generated.merges,[]);
same("inverse.source.forward",V.source.forward.text,I.SOURCE);same("inverse.source.reverse",V.source.reverse.text,I.SOURCE);
same("inverse.source.empty",V.source.preimage,H.ident(""));same("inverse.source.selected",V.source.postimage,H.ident(I.SOURCE));
same("inverse.audit.forward",V.audit.prefix+I.PARENT_FULL+V.audit.suffix,I.FULL);
same("inverse.audit.reverse",I.FULL.slice(V.audit.prefix.length,I.FULL.length-V.audit.suffix.length),I.PARENT_FULL);
same("inverse.audit.generator",V.audit.generator,H.ident(I.GENERATOR));same("inverse.audit.public",V.audit.public,H.ident(I.PUBLIC));same("inverse.audit.full",V.audit.full,H.ident(I.FULL));
same("inverse.audit.prefix",V.audit.prefix,generated.inverse.prefix);same("inverse.audit.suffix",V.audit.suffix,generated.inverse.suffix);
same("original17.binders",main.binders,parent.binders);same("original17.args",main.args,parent.args);same("original17.arity",main.arity,17);
check("original17.parent_first",main.type.trim().startsWith("("+parent.type.trim()+") ∧"));
same("original17.parent.complete",parent,used("seventeen_high_eighteen_shared_b"));
same("original17.parent.source",parent.owner,"b3e516f77445eac26e58ae49c75e628052303d28");
same("original17.parent.calls",(main.body.match(/seventeen_high_eighteen_shared_b\b/g)||[]).length,1);
same("source.imports",[...I.SOURCE.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility"]);
same("source.options",[...I.SOURCE.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]);
check("source.no_unproved_primitives",!/\b(sorry|admit|native_decide|by_contra)\b|\bNat\.find\b|^axiom\b/m.test(R.maskLeanPreservingLength(I.SOURCE)));
check("source.no_port_enumeration",!/\b(decide|interval_cases|fin_cases)\b/.test(R.maskLeanPreservingLength(I.SOURCE)));
const primitive=A.primitive_carry,po=sourceBySHA.get(primitive.source.git_blob);
same("primitive.owner",H.ident(po),primitive.source);same("primitive.span",po.slice(primitive.offset_utf16,primitive.end_utf16),primitive.body);same("primitive.identity",H.ident(primitive.body),primitive.identity);


const contains=(tag,body,rows)=>{for(const[id,s]of rows)check(tag+"."+id,body.includes(s));};
for(const c of A.copied_private){
 const body=required("donor."+c.name,sourceBySHA.get(c.owner.git_blob)),old=E.apiDecl(body,c.name,c.owner.git_blob);
 old.body=clean(old.body);old.declaration=clean(old.declaration);
 for(const key of ["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration"])same("donor.owner."+c.name+"."+key,old[key],c.declaration[key]);
 same("donor.literal."+c.name,old.declaration,own(c.name).declaration);
 same("donor.selected."+c.name,c.selected,own(c.name));
}
for(const w of A.window_adaptations){
 const body=required("window.owner."+w.old.name,sourceBySHA.get(w.old.owner)),old=E.apiDecl(body,w.old.name,w.old.owner);
 old.body=clean(old.body);old.declaration=clean(old.declaration);
 same("window.old."+w.old.name,old,w.old);
 const expected=old.declaration.replace(/\b[A-Za-z_][A-Za-z0-9_]*\b/g,t=>w.identifier_map[t]||t);
 same("window.forward."+w.newName,expected,own(w.newName).declaration);
 const reverse=Object.fromEntries(Object.entries(w.identifier_map).map(([a,b])=>[b,a]));
 const restored=own(w.newName).declaration.replace(/\b[A-Za-z_][A-Za-z0-9_]*\b/g,t=>reverse[t]||t);
 same("window.reverse."+w.newName,restored,old.declaration);
}
const window=own("ActualCInverseWindow"),windowProof=own("actual_c_inverse_window"),scalar=own("joint_c_tail"),base=own("eighteen_inverse_shared"),profile=own("EighteenJointCData"),actual=own("actual_shared_c_profile"),at=own("HighEighteenSharedCAt"),local=own("actual_shared_c_from_incoming"),data=own("SeventeenHighEighteenSharedCData");
same("inverse.scalar.result",V.scalar_to_actual.scalar_result,scalar.type);
same("inverse.scalar.definition",V.scalar_to_actual.definition,profile);
same("substitution.supply",S.actual_substitution,V.scalar_to_actual.actual_substitution);
same("substitution.symbolic",C.variables_are_actual_after_substitution,V.scalar_to_actual.actual_substitution);
same("substitution.count",Object.keys(S.actual_substitution).length,17);
const sub=scalar.type.replace(/\b[A-Za-z_][A-Za-z0-9_]*\b/g,t=>Object.hasOwn(S.actual_substitution,t)?"("+S.actual_substitution[t]+")":t);
const expectedProfile="EighteenJointBData L a b s ∧\n  ActualCInverseWindow L b c (s - 2) ∧ ActualCInverseWindow L b c s ∧\n  (carry b s = 1 →\n    "+sub+")";
same("substitution.full_profile",profile.body,expectedProfile);
contains("window.incoming",window.body,[["C_supplier","EightSevenSecondIncoming L b c"],["previous","NongrowingBInverse (c (s - 1)) (b (s - 1))"],["current","NongrowingBInverse (c s) (b s)"],["following","NongrowingBInverse (c (s + 1)) (b (s + 1))"]]);
check("window.no_B_prefix_predicate",!window.body.includes("EightAcceptedIncoming"));
contains("window.actual_proof",windowProof.body,[["admissible","have hc := incoming.1"],["terminal","have endC := incoming.2.1"],["full_map","have mapC := incoming.2.2.1"],["previous_room","actual_ng_cell L c (s - 1) hc endC (by omega)"],["next_room","actual_ng_cell L c (s + 1) hc endC room"],["previous_index","have previousNext : s - 1 + 1 = s := by omega"],["following_index","have followingNext : s + 1 + 1 = s + 2 := by omega"]]);
same("window.inverse_calls",(windowProof.body.match(/cell_inverse _ _ _ _ _ _/g)||[]).length,3);
same("output18.full_contract",norm(base.type),norm("l ≤ 1 ∧ h ≤ l ∧ lo = h ∧ bi = l ∧ x + l = 9 + 10 * h"));
contains("scalar.inputs",scalar.binders,[
 ["first","NongrowingBInverse x 18 l h l1 h1"],["middle","NongrowingBInverse y out1 l1 h1 l2 h2"],["last","NongrowingBInverse z out2 l2 h2 l3 h3"],
 ["first_output","out1 + 1 = (7 + 9 * c4) / 2 + 10 * b4"],["second_output","out2 + b4 = (2 + 9 * c5 + b4) / 2 + 10 * b5"],["shared_tail","b5 + c4 = 1"]]);
contains("scalar.result",scalar.type,[["low_bound","l ≤ 1"],["back_order","h ≤ l"],["first_low","l1 = h"],["first_back","h1 = l"],["first_value","x + l = 9 + 10 * h"],["second_low","l2 = l"],["second_back","h2 = (c4 + h) % 2"],["middle_value","y + h = (out1 + h) / 2 + 10 * l"],["last_low","l3 = h2"],["last_back","h3 = (out2 + l) % 2"],["last_value","z + l = (out2 + l) / 2 + 10 * h2"],["joint_bound","h + c4 + b4 ≤ 2 + c5"],["conditional_tail","c4 = 1 → b4 = 1 → c5 = 0 →"],["tail_affine","h = 0 ∧ x + l = 9 ∧ y = 8 + 10 * l ∧ z + l = 10"],["tail_cuts","l1 = 0 ∧ h1 = l ∧ l2 = l ∧ h2 = 1 ∧ l3 = 1 ∧ h3 = l"]]);
contains("scalar.proof",scalar.body,[["correct_first_cell","eighteen_inverse_shared x l h l1 h1 first"],["middle_non9","have middleNotNine : out1 ≠ 9 := by omega"],["last_non9","have lastNotNine : out2 ≠ 9 := by omega"],["actual_low","have actualLow : l = 1 := by omega"],["zero_target","have targetZero : out2 = 0 := by omega"],["zero_back","have reflectedZero : h2 = 0 := by omega"],["actual_back","have actualBack : h = 0 := by omega"]]);
contains("actual.profile",actual.body,[["earlier_positive","have earlierPositive := shared.2.1.1"],["room","have room := shared.2.2.1.2.1"],["three","have three : 3 ≤ s := by omega"],["early_C","actual_c_inverse_window L b c (s - 2) incoming"],["late_C","actual_c_inverse_window L b c s incoming (by omega) room"],["whole_B_first","refine ⟨shared, earlyC, lateC, ?_⟩"],["guard","intro bHigh"],["true_B_current","have currentB := lateB.2.2.2.2.1"],["true_B_next","have followingB := lateB.2.2.2.2.2"],["B18","have bEighteen : b (s - 1) = 18 := by omega"],["same_three_C","joint_c_tail"],["shared_tail","have sharedBTail : carry b (s + 2) + carry a (s + 1) = 1 := by"]]);
check("actual.room_before_windows",actual.body.indexOf("have room :=")<actual.body.indexOf("actual_c_inverse_window"));
check("actual.positive_before_windows",actual.body.indexOf("have three :")<actual.body.indexOf("actual_c_inverse_window"));
contains("actual.scalar_call",actual.body,[["ordinary","(carry c s) (carry c (s + 1)) (carry c (s + 2))"],["reflected","(carry c (L - s)) (carry c (L - (s + 1))) (carry c (L - (s + 2)))"],["tail_A","(carry a (s + 1)) (carry a (s + 2))"],["tail_B","(carry b (s + 1)) (carry b (s + 2)) (b s) (b (s + 1))"],["full_premises","first middle last c4b c5b b4b b5b firstOutput afterCoefficient sharedBTail"]]);
check("At.whole_B_first",at.body.startsWith("HighEighteenSharedBAt L W P a r u v q h p g b s ∧"));
contains("At.full_guards",at.body,[["C","EightSevenSecondIncoming L b c"],["regularQ9","q (s + 1) = 9 →"],["Uout","carry u (s + 1) = 0 →"],["Vout","carry v (s + 1) = 1 →"],["nextV","v (s + 1) = 14 →"],["kappa1","carry r (s + 1) = 1 →"],["result","EighteenJointCData L a b c s"]]);
contains("At.proof",local.body,[["retained","refine ⟨incoming, cIncoming, ?_⟩"],["same_B","incoming.2 regularNine uOutZero vOutOne nextVFourteen rOutOne"],["same_C","actual_shared_c_profile L a b c s cIncoming shared"]]);
contains("endpoint.proof",main.body,[["retain_parent","refine ⟨retained, ?_⟩"],["same_data","have supplied := retained.2 k hk exited before i data"],["same_count","supplied.2 count positive bounded walk eighteen"],["same_exit","⟨sameExit, actual_shared_c_from_incoming"],["existing_C_supplier","(i + 2 * count) old.2.1 incoming"]]);
for(const token of ["HighDirectFlatWalk W P q h p g u v i (3 + k) count","3 + k = i + 2 * count + 1","0 < count → i + 2 * count ≤ 3 + k →"])check("endpoint.data."+token,data.body.includes(token));
check("endpoint.no_new_transport",!/high_direct_flat_to_existing_exit|Classical\.choose|Nat\.find/.test(main.body));
same("supply.original17.parent",S.original17.parent,parent);same("supply.original17.selected",S.original17.selected,main);same("supply.original17.args",S.original17.same_arguments,parent.args);
same("supply.C.contract",S.C_supplier.contract,used("EightSevenSecondIncoming"));same("supply.C.projection",S.C_supplier.projection,"old.2.1");
same("supply.next.contract",S.next_consumer.contract,used("EightSevenOuterIncoming"));same("supply.next.projection",S.next_consumer.projection,"old.2.2.1");
same("supply.new_predicate.count",S.new_predicates.length,4);for(const d of S.new_predicates){same("supply.predicate."+d.name+".body",d.full_body,own(d.name).body);same("supply.predicate."+d.name+".binders",d.binders,own(d.name).binders);}
same("supply.B_guard",S.guard_chain.new_B18_subcontract,"carry b s = 1");same("supply.tail_guards",S.guard_chain.zero_tail_consequent,["carry a (s + 1) = 1","carry b (s + 1) = 1","carry a (s + 2) = 0"]);
check("scope.raw17_return_qualification",S.parent_scope.includes("FirstGReturn/PostReturn are not part"));
check("scope.no_kappa1_exclusion",A.scope.no_whole_kappa1_exclusion===true);
same("scope.no_new_inputs",A.scope.added_original17_inputs,0);

function polynomial(x){
 if(typeof x==="number")return {"":x};
 if(typeof x==="string")return {[x]:1};
 const[op,...args]=x;
 if(op==="mul"){const[factor,child]=args;if(typeof factor!=="number")throw Error("nonlinear certificate");return Object.fromEntries(Object.entries(polynomial(child)).map(([k,v])=>[k,factor*v]));}
 if(op!=="add"&&op!=="sub")throw Error("unknown certificate operation");
 const out={};args.forEach((child,i)=>{const sign=op==="sub"&&i>0?-1:1;for(const[k,v]of Object.entries(polynomial(child)))out[k]=(out[k]||0)+sign*v;});return out;
}
const canonical=p=>Object.fromEntries(Object.entries(p).filter(([,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));
same("symbolic.identity_count",C.identities.length,4);
for(const id of C.identities)same("symbolic."+id.id,canonical(polynomial(id.left)),canonical(polynomial(id.right)));
const X=JSON.parse(I.REJECTED),values=X.counterconfiguration;
for(const[label,x]of Object.entries(values)){
 check("counter."+label+".coefficient",x.x<=18);
 check("counter."+label+".carry_bounds",[x.l,x.h,x.lo,x.bi].every(y=>y>=0&&y<=1));
 same("counter."+label+".ordinary",x.lo,Math.floor((x.x+x.l)/10));
 same("counter."+label+".reflected",x.h,Math.floor((x.x+x.bi)/10));
 same("counter."+label+".emission",x.y+10*(x.lo+x.h),2*x.x+x.l+x.bi);
 same("counter."+label+".parity",x.bi,(x.y+x.l)%2);
 check("counter."+label+".full_inverse",(x.lo===x.h&&x.x+x.l===Math.floor((x.y+x.l)/2)+10*x.h)||(x.y===9&&x.x===9&&x.l+x.h===1&&x.lo===x.l&&x.bi===x.h));
}
same("counter.shared.first_low",values.first.lo,values.middle.l);same("counter.shared.first_back",values.first.bi,values.middle.h);
same("counter.shared.second_low",values.middle.lo,values.last.l);same("counter.shared.second_back",values.middle.bi,values.last.h);
check("counter.rejects_all_equal",!(values.first.l===values.first.h&&values.first.h===values.first.lo&&values.first.lo===values.first.bi));
same("counter.selected_affine.first",values.first.x+values.first.l,9);same("counter.selected_affine.middle",values.middle.x,8+10*values.first.l);same("counter.selected_affine.last",values.last.x+values.first.l,10);
same("counter.record.identity",H.ident(I.REJECTED),C.preserved_counterconfiguration);
const PA=JSON.parse(I.PARENT_API),PC=JSON.parse(I.PARENT_COMPLETE),PD=JSON.parse(I.PARENT_PEER_DECISION),PR=JSON.parse(I.PARENT_PEER_RECEIPT),PP=JSON.parse(I.PARENT_PEER_COMPLETE);
same("parent.source",PA.selected.source,A.direct_imports[0].source);same("parent.author.complete",H.ident(I.PARENT_COMPLETE),A.direct_imports[0].author_complete);
same("parent.author.receipt",H.ident(I.PARENT_RECEIPT),A.direct_imports[0].author_receipt);
same("parent.peer.decision",H.ident(I.PARENT_PEER_DECISION),A.direct_imports[0].peer_decision);same("parent.peer.complete",H.ident(I.PARENT_PEER_COMPLETE),A.direct_imports[0].peer_complete);same("parent.peer.receipt",H.ident(I.PARENT_PEER_RECEIPT),A.direct_imports[0].peer_receipt);
same("parent.peer.source",PD.source,A.direct_imports[0].source);same("parent.peer.source_complete",PP.source,A.direct_imports[0].source);same("parent.peer.receipt_complete",PR.complete,H.ident(I.PARENT_PEER_COMPLETE));
same("parent.peer.status",PD.status,"PASS_INDEPENDENT_SOURCE_API_SCOPE_ONLY_UNCOMPILED");same("parent.peer.counts",PD.verification.root_counts,{total:2597,passed:2597,failed:0});
for(const record of PP.records){const identity=H.ident(record.body);for(const k of ["bytes","sha256","git_blob"])same("parent.peer.member."+record.path+"."+k,identity[k],record.identity[k]);}
for(const record of PC.members){const identity=H.ident(record.body);for(const k of ["bytes","sha256","git_blob"])same("parent.author.member."+record.role+"."+k,identity[k],record.identity[k]);}
const correction=required("PARENT_COMPLETE.PARENT_SCOPE_CORRECTION",PC.members.find(m=>m.role==="PARENT_SCOPE_CORRECTION")),evidence=required("PARENT_COMPLETE.PARENT_SCOPE_EVIDENCE",PC.members.find(m=>m.role==="PARENT_SCOPE_EVIDENCE"));
const scope=JSON.parse(correction.body),ev=JSON.parse(evidence.body),definition=required("PARENT_SCOPE_EVIDENCE.first_exit_declaration",ev.literal_evidence.first_exit_declaration);
same("parent.scope.correction_reference",ev.preserved_wording_addendum,correction.identity);
const owner=required("PARENT_SCOPE_EVIDENCE.defining_source",sourceBySHA.get(ev.literal_evidence.defining_source.git_blob)),decl=E.apiDecl(owner,"EightFirstExitData",ev.literal_evidence.defining_source.git_blob);decl.body=clean(decl.body);decl.declaration=clean(decl.declaration);
for(const key of ["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration"])same("parent.scope.definition."+key,decl[key],definition[key]);
same("argument.source",G.source,H.ident(I.SOURCE));same("argument.topics",G.topics.length,32);
for(const field of ["lean","native","host","provider","ref","enumeration"]){same("execution.api."+field,A.execution[field],0);same("execution.supply."+field,S.execution[field],0);}
const failed=checks.filter(x=>!x.pass);
return {schema:"P196.R442.SOURCE_DATA_REPORT.v1",source:H.ident(I.SOURCE),public_inventory:inv(pub),full_inventory:inv(full),total:checks.length,passed:checks.length-failed.length,failed,checks,mathematical_topics:G.topics.length,status:failed.length===0?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"SOURCE_DATA_CHECK_FAILURE",execution:{lean:0,native:0,host:0,provider:0,ref:0,enumeration:0,explicit_counterconfiguration_cells:3}};
};