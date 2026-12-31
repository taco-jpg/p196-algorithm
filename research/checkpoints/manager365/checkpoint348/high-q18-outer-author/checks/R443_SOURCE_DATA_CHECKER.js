return function(I,M){
"use strict";
const Z=JSON.parse(I.HELPERS),H=Function(Z.H)(),E=Function(Z.E+";return {apiDecl,binderArgs};")(),R=Function(Z.R+";return {maskLeanPreservingLength,topBoundary};")(),P=Function(I.PARSER)();
const A=JSON.parse(I.API),V=JSON.parse(I.INVERSE),S=JSON.parse(I.SUPPLY),G=JSON.parse(I.ARGUMENT),C=JSON.parse(I.SYMBOLIC),checks=[];
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),clean=s=>s.slice(0,R.maskLeanPreservingLength(s).trimEnd().length).trimEnd(),norm=s=>R.maskLeanPreservingLength(s).replace(/\s+/g," ").trim();
function check(id,ok,detail){checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});}
function same(id,a,b){check(id,eq(a,b),eq(a,b)?undefined:{actual:a,expected:b});}
same("input.roles.unique",new Set(M.inputs.map(x=>x.role)).size,M.inputs.length);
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
const main=own("seventeen_high_eighteen_shared_outer"),parent=A.original17_parent,publicDecls=A.declarations.filter(d=>!d.header.startsWith("private "));
const pub=P.blocks(I.PUBLIC),full=P.blocks(I.FULL),prior=P.blocks(I.PARENT_FULL);
const inv=bs=>[bs.length,bs.reduce((n,b)=>n+b.args.length,0),bs.filter(b=>/^(?:exact Iff\.rfl|exact rfl|funext\b|constructor\b)/.test(b.proof)).length];
same("inventory.public",inv(pub),[6,70,5]);same("inventory.full",inv(full),[519,5385,303]);same("inventory.parent",inv(prior),[513,5315,298]);
same("inventory.public.metadata",A.counts.public,inv(pub));same("inventory.full.metadata",A.counts.full,inv(full));same("inventory.parent.metadata",A.counts.parent,inv(prior));
same("api.used.count",A.used_contracts.length,134);same("api.own.count",A.declarations.length,20);same("api.private_copies.count",A.copied_private.length,8);
same("full.query.uniqueness",new Set(full.map(b=>b.query)).size,519);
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
same("original17.parent.complete",parent,used("seventeen_high_eighteen_shared_c"));
same("original17.parent.source",parent.owner,"28fa416695e8e7960ea3fa85fadd029bc9e7024a");
same("original17.parent.calls",(main.body.match(/seventeen_high_eighteen_shared_c\b/g)||[]).length,1);
same("source.imports",[...I.SOURCE.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility"]);
same("source.options",[...I.SOURCE.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]);
check("source.no_unproved_primitives",!/\b(sorry|admit|native_decide|by_contra)\b|\bNat\.find\b|^axiom\b/m.test(R.maskLeanPreservingLength(I.SOURCE)));
check("source.no_port_enumeration",!/\b(decide|interval_cases|fin_cases)\b/.test(R.maskLeanPreservingLength(I.SOURCE)));
const primitive=A.primitive_carry,po=sourceBySHA.get(primitive.source.git_blob);
same("primitive.owner",H.ident(po),primitive.source);same("primitive.span",po.slice(primitive.offset_utf16,primitive.end_utf16),primitive.body);same("primitive.identity",H.ident(primitive.body),primitive.identity);


const contains=(tag,body,rows)=>{for(const[id,s]of rows)check(tag+"."+id,body.includes(s));};
for(const c of A.copied_private){
 const body=required("donor."+c.name,sourceBySHA.get(c.owner.git_blob)),old=E.apiDecl(body,c.name,c.owner.git_blob);
 old.body=clean(old.body);old.declaration=clean(old.declaration);
 same("donor.owner_identity."+c.name,H.ident(body),c.owner);
 same("donor.literal."+c.name,old.declaration,own(c.name).declaration);
 same("donor.record."+c.name,c.declaration,old.declaration);
 same("donor.selected."+c.name,c.selected,own(c.name).declaration);
}
const replaceOnce=(text,a,b)=>{const at=text.indexOf(a);if(at<0||text.indexOf(a,at+a.length)>=0)throw Error("NON_UNIQUE_INVERSE_SPAN");return text.slice(0,at)+b+text.slice(at+a.length);};
let forward=I.PARTIAL;for(const p of V.partial.patches)forward=replaceOnce(forward,p.before,p.after);
let reverse=I.SOURCE;for(const p of [...V.partial.patches].reverse())reverse=replaceOnce(reverse,p.after,p.before);
same("partial.forward",forward,I.SOURCE);same("partial.reverse",reverse,I.PARTIAL);
same("partial.identity",V.partial.identity,H.ident(I.PARTIAL));same("partial.span_count",V.partial.patches.length,3);
same("partial.growing_scalar_literal",clean(E.apiDecl(I.PARTIAL,"growing_three_fifteen_shared",H.ident(I.PARTIAL).git_blob).declaration),own("growing_three_fifteen_shared").declaration);
same("full.terminal_rfl",full.filter(b=>/^(?:exact Iff\.rfl|exact rfl)\b/.test(b.proof)).length,297);
same("full.other_body_checks",full.filter(b=>/^(?:funext\b|constructor\b)/.test(b.proof)).length,6);
for(const d of publicDecls.filter(x=>x.kind==="def")){
 const supplied=required("SAME_SUPPLY.new_predicates."+d.name,S.new_predicates.find(x=>x.name===d.name));
 same("supply.predicate."+d.name,supplied.full_body,d.body);
 same("supply.predicate.binders."+d.name,supplied.binders,d.binders);
}
same("supply.original17.binders",S.original17.binders,main.binders);same("supply.original17.args",S.original17.args,main.args);
same("supply.original17.parent",S.original17.parent_type,parent.type);
same("supply.original17.arity",S.original17.arity,17);
same("supply.outer_projection",S.outer_supplier.projection,"old.2.2.1");
same("supply.outer_contract",S.outer_supplier.contract,used("EightSevenOuterIncoming"));
same("supply.full_old",S.outer_supplier.full_old,used("EightSeventeenOlderData"));
same("supply.generic_F_window",S.generic_growing_window.contract,used("ActualAGrowingWindow"));
same("supply.actual_recurrence",S.room_and_reflection.declaration,used("folded_carry_transition"));
same("supply.actual_substitution",S.actual_substitution,{before:"e (s - 1)",x:"f (s - 1)",y:"f s",z:"f (s - 2)",w:"f (s + 1)",a0:"carry f (s - 2)",a1:"carry f (s - 1)",a2:"carry f s",a3:"carry f (s + 1)",a4:"carry f (s + 2)",b0:"carry f (J - (s - 2))",b1:"carry f (J - (s - 1))",b2:"carry f (J - s)",b3:"carry f (J - (s + 1))",b4:"carry f (J - (s + 2))"});
same("supply.actual_substitution_count",Object.keys(S.actual_substitution).length,15);
const window=own("ActualOuterInverseWindow"),windowProof=own("actual_outer_inverse_window"),profile=own("OuterNineThreeFifteenAt"),actual=own("actual_outer_nine_three_fifteen"),joint=own("EighteenJointOuterData"),jointProof=own("actual_joint_outer"),at=own("HighEighteenSharedOuterAt"),local=own("actual_shared_outer_from_incoming"),data=own("SeventeenHighEighteenSharedOuterData"),scalar=own("growing_three_fifteen_shared"),ng=own("nongrowing_nine_eight_ten_shared");
contains("outer_window",window.body,[["prefix_supplier","EightSevenOuterIncoming L J c e f"],["previous","NongrowingBInverse (e (s - 1)) (c (s - 1))"],["current","NongrowingBInverse (e s) (c s)"],["following","NongrowingBInverse (e (s + 1)) (c (s + 1))"]]);
check("outer_window.not_C_specific",!window.body.includes("EightSevenSecondIncoming"));
check("outer_window.not_B_specific",!window.body.includes("EightAcceptedIncoming"));
contains("outer_window.proof",windowProof.body,[["admissible","have he := incoming.2.1"],["terminal","have endE := incoming.2.2.1"],["map","have mapE := incoming.2.2.2.1"],["previous_map","rw [mapE (s - 1) (by omega), previousNext] at previous"],["current_map","rw [mapE s (by omega)] at current"],["following_map","rw [mapE (s + 1) room, followingNext] at following"]]);
same("outer_window.three_inverse_calls",(windowProof.body.match(/cell_inverse _ _ _ _ _ _/g)||[]).length,3);
contains("nongrowing",ng.type,[["two_target9_modes","((x = 9 ∧ h0 = 0) ∨ (x = 14 ∧ h0 = 1))"],["current3","y = 3"],["following15","z = 15"],["prior_low","l0 = 1"],["nextlow","l2 = 0"],["nextback","h2 = 1"]]);
contains("nongrowing.modes",ng.body,[["current_regular","rcases currentModes with regular | exceptional"],["following_regular","rcases followingModes with regular | exceptional"],["previous_exception_retained","rcases previousModes with regular | exceptional"]]);
contains("growing.header",scalar.header,[["previous","GCell x z before a1 b0 a2 b1 b2"],["current","GCell y x 3 a2 b1 a3 b2 b3"],["following","GCell w y 15 a3 b2 a4 b3 b4"],["actual_z_bound","zb : z ≤ 18"],["actual_a0_bound","a0b : a0 ≤ 1"],["prior_low","previousLow : a1 = (z + a0) / 10"],["prior_reflected","previousBack : b0 = (z + b1) / 10"]]);
contains("growing.proof",scalar.body,[["upper_remainder","have lowRemainder : y + a2 ≤ 3 + 10 * a3 := by omega"],["lower_remainder","have reflectedRemainder : 6 + 10 * b2 ≤ y + b3 := by omega"],["actual_nine_split","by_cases nine : y = 9"],["offnine_join","quotient_pair_off_nine y a2 b3 a3 b2"],["actual_bit_join","quotient_pair_off_nine z a0 b1 a1 b0"],["previous_bound","have beforeBound : before ≤ 13 := by omega"]]);
contains("growing.result",scalar.type,[["coefficients","x = 13 ∧ y = 9 ∧ w = 5"],["ordinary","a2 = 1 ∧ a3 = 1 ∧ a4 = 0"],["reflected","b1 = 1 ∧ b2 = 0 ∧ b3 = 0"],["before_bound","before ≤ 13"],["guarded_earlier","before = 9 → z = 5 + 9 * a1 ∧ b0 = a1"]]);
contains("actual.E",actual.body,[["full_current_input","window :"],["previous_rewrite","rw [previousC, lowE, backE] at previousE"],["current_rewrite","rw [currentC, lowE, backE] at currentE"],["following_rewrite","rw [followingC] at followingE"]].filter(x=>x[0]!=="full_current_input"));
contains("actual.room",actual.body,[["real_symmetry","he.2.2.2.1 0 (by omega)"],["true_width_index","have endIndex : L - 1 - 0 = J := by omega"],["head","rw [endIndex, e0] at symmetricEnd"],["true_bound","have roomF : s + 1 < J := by"],["boundary","have boundary : s + 1 = J := by omega"],["terminal_contradiction","rw [boundary] at followingEFifteen"]]);
const roomAt=actual.body.indexOf("have roomF"),firstWindowAt=actual.body.indexOf("have previousFWindow"),firstMapAt=actual.body.indexOf("have firstF"),followingMapAt=actual.body.indexOf("have nextF");
check("actual.room_before_windows",roomAt>=0&&roomAt<firstWindowAt);check("actual.room_before_all_F_cells",roomAt>=0&&roomAt<firstMapAt&&firstMapAt<followingMapAt);
contains("actual.F_windows",actual.body,[["previous","actual_a_window J L f e (s - 1)"],["current","actual_a_window J L f e s"],["map","(by omega) hf endF mapF"],["first_cell","actual_growing_cell J f (s - 1) hf endF"],["current_cell","actual_growing_cell J f s hf endF"],["following_cell","actual_growing_cell J f (s + 1) hf endF (by omega) roomF"]]);
contains("actual.recurrence",actual.body,[["same_row","folded_carry_transition f J (s - 2)"],["ordinary_normalization","have beforeNext : s - 2 + 1 = s - 1 := by omega"],["reflected_normalization","have beforeReflected : J - 1 - (s - 2) = J - (s - 1) := by omega"],["both_from_actual","actualBefore.1 actualBefore.2"],["true_carry_bound","have cb := carry_bounded f J hf.2.2.1"],["true_coefficient_bound","(hf.2.2.1 (s - 2) (by omega))"]]);
check("actual.no_new_recurrence_caller",!actual.binders.includes("previousLow")&&!actual.binders.includes("previousBack"));
const actualCall="growing_three_fifteen_shared "+Object.values(S.actual_substitution).map(x=>"("+x+")").join(" ");
check("actual.scalar_data_arguments",norm(actual.body).includes(norm(actualCall)));
contains("actual.selection",actual.body,[["both_modes","rcases priorEModes with exceptional | regular"],["exception_retained","exact exceptional"],["regular_value","have regularValue := regular.1"],["shared_earlier","have olderF := predecessorRelation priorENine.1"]]);
contains("profile",profile.body,[["actual_E_window","ActualOuterInverseWindow L J c e f s"],["intrinsic_room","3 ≤ s ∧ s + 1 < J"],["previous_F_window","ActualAGrowingWindow J L f e (s - 1)"],["current_F_window","ActualAGrowingWindow J L f e s"],["E_values","e (s - 1) = 9 ∧ e s = 3 ∧ e (s + 1) = 15"],["F_far","f (s - 2) = 5 + 9 * carry f (s - 1)"],["F_values","f (s - 1) = 13 ∧ f s = 9 ∧ f (s + 1) = 5"],["F_far_cut","carry f (J - (s - 2)) = carry f (s - 1)"],["F_low","carry f s = 1 ∧ carry f (s + 1) = 1 ∧ carry f (s + 2) = 0"],["F_back","carry f (J - s) = 0 ∧ carry f (J - (s + 1)) = 0"]]);
check("joint.whole_C_first",joint.body.startsWith("EighteenJointCData L a b c s ∧"));
contains("joint.window_retention",joint.body,[["early","ActualOuterInverseWindow L J c e f (s - 2)"],["late","ActualOuterInverseWindow L J c e f s"]]);
for(const guard of S.guard_chain.joint_consequent_only)check("joint.guard."+guard,joint.body.includes(guard+" →"));
same("joint.guards_literal",S.guard_chain.joint_consequent_only,["carry b s = 1","carry a (s + 1) = 1","carry b (s + 1) = 1","carry a (s + 2) = 0","carry c (s - 1) = 0","carry e s = 1","carry e (L - s) = 0"]);
contains("joint.proof",jointProof.body,[["old_early_room","have earlyPositive := shared.2.1.1"],["old_late_room","have room := shared.2.2.1.2.1"],["positivity","have three : 3 ≤ s := by omega"],["same_actual_C","have constrained := shared.2.2.2 bHigh"],["actual_tail","zeroTail aFirst bFirst aLast"],["local_guards","intro bHigh aFirst bFirst aLast cLow eLow eBack"],["one_profile","exact actual_outer_nine_three_fifteen L J c e f s incoming lateE three"]]);
check("at.whole_C_first",at.body.startsWith("HighEighteenSharedCAt L W P a r u v q h p g b c s ∧"));
contains("at.original_guards",at.body,[["terminalQ","q (s + 1) = 9 →"],["U","carry u (s + 1) = 0 →"],["V","carry v (s + 1) = 1 →"],["Vnext","v (s + 1) = 14 →"],["kappa","carry r (s + 1) = 1 →"]]);
contains("local",local.body,[["whole_parent","refine ⟨incoming, outer, ?_⟩"],["exact_parent_projection","incoming.2.2 regularNine uOutZero vOutOne nextVFourteen rOutOne"],["same_rows","actual_joint_outer L J a b c e f s outer shared"]]);
contains("data",data.body,[["existing_k","∀ k, 6 ≤ k →"],["existing_low","GrowingCoupledLowExit W P q h p g (3 + k)"],["same_before","∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)"],["same_data","HighDirectFlatExitData W P q h p g u v i (3 + k) ∧"],["count","∀ count, 0 < count → i + 2 * count ≤ 3 + k →"],["same_walk","HighDirectFlatWalk W P q h p g u v i (3 + k) count →"],["actual_departure","q (i + 2 * count) = 18 →"],["same_exit","3 + k = i + 2 * count + 1"]]);
contains("endpoint",main.body,[["retained_first","refine ⟨retained, ?_⟩"],["same_supplied","retained.2 k hk exited before i data"],["same_count","supplied.2 count positive bounded walk eighteen"],["same_outer","(i + 2 * count) old.2.2.1 incoming"]]);
check("endpoint.no_fresh_transport",!main.body.includes("to_existing_exit")&&!main.body.includes("Classical.choose"));
same("supply.parent_scope",S.parent_scope,A.direct_imports[0].scope);
check("supply.no_PostReturn_claim",S.parent_scope.includes("does not itself supply FirstGReturn/PostReturn")||S.parent_scope.includes("FirstGReturn/PostReturn are not supplied"));

function polynomial(x){
 if(typeof x==="number")return {"":x};
 if(typeof x==="string")return {[x]:1};
 const[op,...args]=x;
 if(op==="mul"){const[factor,child]=args;if(typeof factor!=="number")throw Error("nonlinear certificate");return Object.fromEntries(Object.entries(polynomial(child)).map(([k,v])=>[k,factor*v]));}
 if(op!=="add"&&op!=="sub")throw Error("unknown certificate operation");
 const out={};args.forEach((child,i)=>{const sign=op==="sub"&&i>0?-1:1;for(const[k,v]of Object.entries(polynomial(child)))out[k]=(out[k]||0)+sign*v;});return out;
}
const canonical=p=>Object.fromEntries(Object.entries(p).filter(([,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));
same("symbolic.identity_count",C.identities.length,7);
for(const id of C.identities)same("symbolic."+id.id,canonical(polynomial(id.left)),canonical(polynomial(id.right)));
const PA=JSON.parse(I.PARENT_API),PC=JSON.parse(I.PARENT_COMPLETE),PD=JSON.parse(I.PARENT_PEER_DECISION),PR=JSON.parse(I.PARENT_PEER_RECEIPT),PP=JSON.parse(I.PARENT_PEER_COMPLETE);
same("parent.source",PA.selected.source,A.direct_imports[0].source);
same("parent.author.complete",H.ident(I.PARENT_COMPLETE),A.direct_imports[0].author_complete);
same("parent.author.receipt",H.ident(I.PARENT_RECEIPT),A.direct_imports[0].author_receipt);
same("parent.peer.decision",H.ident(I.PARENT_PEER_DECISION),A.direct_imports[0].peer_decision);same("parent.peer.complete",H.ident(I.PARENT_PEER_COMPLETE),A.direct_imports[0].peer_complete);same("parent.peer.receipt",H.ident(I.PARENT_PEER_RECEIPT),A.direct_imports[0].peer_receipt);
same("parent.peer.source",PD.source,A.direct_imports[0].source);same("parent.peer.source_complete",PP.source,A.direct_imports[0].source);same("parent.peer.receipt_complete",PR.complete,H.ident(I.PARENT_PEER_COMPLETE));
same("parent.peer.status",PD.status,"PASS_INDEPENDENT_SOURCE_API_SCOPE_ONLY_UNCOMPILED");same("parent.peer.counts",PD.verification.root_counts,{total:2808,passed:2808,failed:0});
for(const record of PP.records){const identity=H.ident(record.body);for(const k of ["bytes","sha256","git_blob"])same("parent.peer.member."+record.path+"."+k,identity[k],record.identity[k]);}
for(const record of PC.members){const identity=H.ident(record.body);for(const k of ["bytes","sha256","git_blob"])same("parent.author.member."+record.role+"."+k,identity[k],record.identity[k]);}
const scope=JSON.parse(I.SCOPE_CORRECTION),ev=JSON.parse(I.SCOPE_EVIDENCE),definition=required("SCOPE_EVIDENCE.first_exit_declaration",ev.literal_evidence.first_exit_declaration);
same("parent.scope.correction_reference",ev.preserved_wording_addendum,H.ident(I.SCOPE_CORRECTION));
const owner=required("SCOPE_EVIDENCE.defining_source",sourceBySHA.get(ev.literal_evidence.defining_source.git_blob)),decl=E.apiDecl(owner,"EightFirstExitData",ev.literal_evidence.defining_source.git_blob);decl.body=clean(decl.body);decl.declaration=clean(decl.declaration);
for(const key of ["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration"])same("parent.scope.definition."+key,decl[key],definition[key]);
same("argument.source",G.source,H.ident(I.SOURCE));same("argument.topics",G.topics.length,34);
for(const field of ["lean","native","host","provider","ref","enumeration"]){same("execution.api."+field,A.execution[field],0);same("execution.supply."+field,S.execution[field],0);}
const failed=checks.filter(x=>!x.pass);
return {schema:"P196.R443.SOURCE_DATA_REPORT.v1",source:H.ident(I.SOURCE),public_inventory:inv(pub),full_inventory:inv(full),total:checks.length,passed:checks.length-failed.length,failed,checks,mathematical_topics:G.topics.length,status:failed.length===0?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"SOURCE_DATA_CHECK_FAILURE",execution:{lean:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
};