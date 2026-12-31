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
const main=own("seventeen_high_eighteen_first_count"),parent=A.original17_parent,publicDecls=A.declarations.filter(d=>!d.header.startsWith("private "));
const pub=P.blocks(I.PUBLIC),full=P.blocks(I.FULL),prior=P.blocks(I.PARENT_FULL);
const inv=bs=>[bs.length,bs.reduce((n,b)=>n+b.args.length,0),bs.filter(b=>/^(?:exact Iff\.rfl|exact rfl|funext\b|constructor\b)/.test(b.proof)).length];
same("inventory.public",inv(pub),[2,33,1]);same("inventory.full",inv(full),[521,5418,304]);same("inventory.parent",inv(prior),[519,5385,303]);
same("inventory.public.metadata",A.counts.public,inv(pub));same("inventory.full.metadata",A.counts.full,inv(full));same("inventory.parent.metadata",A.counts.parent,inv(prior));
same("api.used.count",A.used_contracts.length,140);same("api.own.count",A.declarations.length,9);same("api.private_copies.count",A.copied_private.length,5);
same("full.query.uniqueness",new Set(full.map(b=>b.query)).size,521);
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
same("original17.parent.complete",parent,used("seventeen_high_eighteen_shared_outer"));
same("original17.parent.source",parent.owner,"c72cfacfdde7199b1ae3a62267b2909a874ca6ed");
same("original17.parent.calls",(main.body.match(/seventeen_high_eighteen_shared_outer\b/g)||[]).length,1);
same("source.imports",[...I.SOURCE.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility"]);
same("source.options",[...I.SOURCE.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]);
check("source.no_unproved_primitives",!/\b(sorry|admit|native_decide|by_contra)\b|\bNat\.find\b|^axiom\b/m.test(R.maskLeanPreservingLength(I.SOURCE)));
check("source.no_port_enumeration",!/\b(decide|interval_cases|fin_cases)\b/.test(R.maskLeanPreservingLength(I.SOURCE)));
const primitive=A.primitive_carry,po=sourceBySHA.get(primitive.source.git_blob);
same("primitive.owner",H.ident(po),primitive.source);same("primitive.span",po.slice(primitive.offset_utf16,primitive.end_utf16),primitive.body);same("primitive.identity",H.ident(primitive.body),primitive.identity);


const countProof=own("supplied_high_count_one"),physical=own("no_preceding_high_step"),result=own("SeventeenHighEighteenFirstCountData");
for(const donor of A.copied_private){
 const source=required("donor.owner."+donor.name,sourceBySHA.get(donor.owner.git_blob));
 const decl=E.apiDecl(source,donor.name,donor.owner.git_blob);
 same("donor.complete."+donor.name,clean(decl.declaration),donor.declaration);
 same("donor.selected."+donor.name,own(donor.name).declaration,donor.declaration);
 same("donor.identity."+donor.name,H.ident(source),donor.owner);
}
same("supply.original17.parent",S.original17.parent,parent);
same("supply.original17.selected",S.original17.selected,main);
same("supply.whole_quantified_predicate",S.new_predicates,[result]);
same("supply.system",S.actual_system.system,used("EightEntrySystem"));
same("supply.older",S.actual_system.owner,used("EightSeventeenOlderData"));
same("supply.system.projection",S.actual_system.projection,"old.1.1.1");
same("supply.rows",S.actual_system.unchanged_rows,["a","r","u","v","q","h","p","g","b","c","e","f"]);
same("supply.widths",S.actual_system.unchanged_widths,["L","W","P","J"]);
same("supply.walk",S.chronology.walk,used("HighDirectFlatWalk"));
same("supply.two_step",S.chronology.step,used("HighDirectFlatTwoStepData"));
same("supply.high_state",S.chronology.state,used("HighDirectFlatUVTenAt"));
same("supply.high_middle",S.chronology.middle,used("HighDirectFlatUVMiddleAt"));
same("supply.Rprofile",S.profile_projections.r_definition,used("EighteenZeroRPortsAt"));
same("supply.Aprofile",S.profile_projections.a_definition,used("EighteenHighAProfileAt"));
same("supply.room_owner",S.profile_projections.room_owner,used("ActualCInverseWindow"));
same("supply.whole_outer",S.result.full_outer_first,used("HighEighteenSharedOuterAt"));
same("supply.whole_outer_data",S.result.full_outer_data,used("EighteenJointOuterData"));
same("supply.guard_count",S.guards.length,13);
for(const [id,text] of [
 ["universal_k","∀ k, 6 ≤ k →"],
 ["original_low","GrowingCoupledLowExit W P q h p g (3 + k)"],
 ["original_before","∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)"],
 ["supplied_count","∀ count, 0 < count → i + 2 * count ≤ 3 + k →"],
 ["supplied_walk","HighDirectFlatWalk W P q h p g u v i (3 + k) count →"],
 ["eighteen","q (i + 2 * count) = 18 →"],
 ["regular_nine","q (i + 2 * count + 1) = 9 →"],
 ["Uout","carry u (i + 2 * count + 1) = 0 →"],
 ["Vout","carry v (i + 2 * count + 1) = 1 →"],
 ["Vfollowing","v (i + 2 * count + 1) = 14 →"],
 ["kappa","carry r (i + 2 * count + 1) = 1 →"],
 ["count_one","count = 1 ∧ 3 + k = i + 3 ∧"],
 ["original_entry","HighDirectFlatUVTenAt W P q h p g u v i ∧"],
 ["original_first_step","HighDirectFlatTwoStepData W P q h p g u v i (3 + k) ∧"],
 ["pointwise_parent","HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f (i + 2)"]
])check("result."+id,norm(result.body).includes(norm(text)));
for(const [id,text]of[
 ["whole_parent","have retained := seventeen_high_eighteen_shared_outer"],
 ["system","have system := old.1.1.1"],
 ["supplied_record","have supplied := retained.2 k hk exited before i data"],
 ["same_exit","obtain ⟨sameExit, incoming⟩ := supplied.2 count positive bounded walk eighteen"],
 ["inner_room","have eight : 8 ≤ i + 2 * count := by omega"],
 ["first_step","simpa only [Nat.mul_zero, Nat.add_zero] using walk 0 (by omega)"],
 ["original_entry","exact ⟨one, by omega, data.1, originalStep, entryResult⟩"],
 ["parent_at_entry","simpa only [one, Nat.mul_one] using incoming"]
])check("main."+id,norm(main.body).includes(norm(text)));
check("main.room_before_local_call",main.body.indexOf("have eight")<main.body.indexOf("have one :="));
check("main.no_second_high_transport",!/\b(?:high_ten_to_existing_exit|direct_flat_high_to_existing_exit)\b/.test(main.body));
for(const [id,text]of[
 ["count_split","by_cases one : count = 1"],
 ["count_two","have two : 2 ≤ count := by omega"],
 ["shared_actual","incoming.1.2.2 regularNine uOutZero vOutOne nextVFourteen kappa"],
 ["actual_room","have room := shared.2.2.1.2.1"],
 ["actual_A","have aPorts := shared.1.1"],
 ["last_step","rcases zero with ⟨_prior, lastStep, _earlyA, _earlyB, _lateB, rSupply⟩"],
 ["actual_R","have rPorts := (rSupply regularNine uOutZero vOutOne nextVFourteen).1"],
 ["previous_walk","have previous := walk (count - 2) (by omega)"],
 ["previous_index","i + 2 * (count - 2) = i + 2 * count - 4"],
 ["same_j","rw [previousIndex, sameExit] at previous"],
 ["same_state","system eight room rPorts aPorts kappa lastStep.1 previous"]
])check("count."+id,norm(countProof.body).includes(norm(text)));
check("count.guard_before_walk",countProof.body.indexOf("have two")<countProof.body.indexOf("walk (count - 2)"));
same("count.exactly_one_previous_walk",(countProof.body.match(/walk \(count - 2\)/g)||[]).length,1);
check("count.no_new_selection",!/\b(?:Classical\.choose|Exists\.choose|high_ten_to_existing_exit)\b/.test(countProof.body));
for(const [id,text]of[
 ["same_system","system : EightEntrySystem L W P a r u v q h p g"],
 ["room","(eight : 8 ≤ s) (room : s + 1 < L)"],
 ["same_R","rPorts : EighteenZeroRPortsAt W r s"],
 ["same_A","aPorts : EighteenHighAProfileAt L a s"],
 ["kappa","kappa : carry r (s + 1) = 1"],
 ["current","current : HighDirectFlatUVTenAt W P q h p g u v (s - 2)"],
 ["previous","previous : HighDirectFlatTwoStepData W P q h p g u v (s - 4) (s + 1)"]
])check("physical.header."+id,norm(physical.header).includes(norm(text)));
for(const [id,text]of[
 ["Rcurrent","actual_ng_cell W r (s - 2) ar endR (by omega)"],
 ["Ucurrent","have currentU : u (s - 2) = 16 := by omega"],
 ["Vout","have currentVOut : carry v (s - 1) = 1 := by omega"],
 ["Vback","have currentVBack : carry v (W - (s - 2)) = 1 := by omega"],
 ["real_high","have precedingHigh := previous.1"],
 ["real_middle","have middle := previous.2.2.2.2.2.1"],
 ["Ulower","have largePreviousU : 16 ≤ u (s - 3) := by"],
 ["Rprevious","actual_ng_cell W r (s - 3) ar endR (by omega)"],
 ["Rsmall","have smallPreviousR : r (s - 3) ≤ 8 := by omega"],
 ["Rback","have previousRBack : carry r (W - (s - 3)) = 0 := by omega"],
 ["Aolder","actual_growing_cell L a (s - 4) aa endA (by omega) (by omega)"],
 ["Aprevious","actual_growing_cell L a (s - 3) aa endA (by omega) (by omega)"],
 ["Azero","have olderAZero : a (s - 4) = 0 := by omega"],
 ["Alow","have previousALowZero : carry a (s - 3) = 0 := by omega"],
 ["Aback","have olderABackZero : carry a (L - (s - 4)) = 0 := by omega"],
 ["Reight","have previousREight : r (s - 3) = 8 := by omega"],
 ["Ularger","have largerPreviousU : 17 ≤ u (s - 3) := by omega"],
 ["middle_exact","u (s - 3) = 18 ∧ carry u (s - 3) = 1 ∧ carry v (s - 3) = 0"],
 ["Rin","have previousRIn : carry r (s - 3) = 1 := by omega"],
 ["Ueleven","have olderUEleven : u (s - 4) = 11 := by omega"],
 ["Rolder","actual_ng_cell W r (s - 4) ar endR (by omega)"],
 ["Rfifteen","have olderRFifteen : r (s - 4) = 15 := by omega"],
 ["far_actual","folded_carry_transition a L (s - 5) (by omega) aa.2.2.2.1"],
 ["far_reflection","L - 1 - (s - 5) = L - (s - 4)"],
 ["far_bound","aa.2.2.1 (s - 5) (by omega)"],
 ["far_equation","have farActualBack := farPrevious.2"]
])check("physical."+id,norm(physical.body).includes(norm(text)));
same("physical.ng_cell_count",(physical.body.match(/actual_ng_cell W r/g)||[]).length,3);
same("physical.growing_cell_count",(physical.body.match(/actual_growing_cell L a/g)||[]).length,2);
same("physical.actual_reflected_count",(physical.body.match(/folded_carry_transition a L/g)||[]).length,1);
check("physical.final_omega",physical.body.trim().endsWith("omega"));
check("physical.no_new_ancestor",!physical.binders.includes("b c e f"));
check("scope.delta_retained",S.remaining.delta.includes("Both actual delta"));
check("scope.E_inlets_retained",S.remaining.e_inlets.includes("No E inlet"));
check("scope.no_whole_exclusion",S.remaining.scope.includes("not whole Q18"));
check("scope.no_return_invention",S.parent_scope.literal.includes("does not add FirstGReturn/PostReturn"));
same("argument.remaining",G.remaining,S.remaining);
same("argument.binders",G.assumptions,main.binders);
same("symbolic.source",C.source,H.ident(I.SOURCE));
same("symbolic.enumeration",C.enumeration,false);

function polynomial(x){
 if(typeof x==="number")return {"":x};
 if(typeof x==="string")return {[x]:1};
 const[op,...args]=x;
 if(op==="mul"){const[factor,child]=args;if(typeof factor!=="number")throw Error("nonlinear certificate");return Object.fromEntries(Object.entries(polynomial(child)).map(([k,v])=>[k,factor*v]));}
 if(op!=="add"&&op!=="sub")throw Error("unknown certificate operation");
 const out={};args.forEach((child,i)=>{const sign=op==="sub"&&i>0?-1:1;for(const[k,v]of Object.entries(polynomial(child)))out[k]=(out[k]||0)+sign*v;});return out;
}
const canonical=p=>Object.fromEntries(Object.entries(p).filter(([,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));
same("symbolic.identity_count",C.identities.length,8);
for(const id of C.identities)same("symbolic."+id.id,canonical(polynomial(id.left)),canonical(polynomial(id.right)));
const PA=JSON.parse(I.PARENT_API),PC=JSON.parse(I.PARENT_COMPLETE),PD=JSON.parse(I.PARENT_PEER_DECISION),PR=JSON.parse(I.PARENT_PEER_RECEIPT),PP=JSON.parse(I.PARENT_PEER_COMPLETE);
same("parent.source",PA.selected.source,A.direct_imports[0].source);
same("parent.author.complete",H.ident(I.PARENT_COMPLETE),A.direct_imports[0].author_complete);
same("parent.author.receipt",H.ident(I.PARENT_RECEIPT),A.direct_imports[0].author_receipt);
same("parent.peer.decision",H.ident(I.PARENT_PEER_DECISION),A.direct_imports[0].peer_decision);same("parent.peer.complete",H.ident(I.PARENT_PEER_COMPLETE),A.direct_imports[0].peer_complete);same("parent.peer.receipt",H.ident(I.PARENT_PEER_RECEIPT),A.direct_imports[0].peer_receipt);
same("parent.peer.source",PD.source,A.direct_imports[0].source);same("parent.peer.source_complete",PP.selected.source,A.direct_imports[0].source);same("parent.peer.receipt_complete",PR.complete,H.ident(I.PARENT_PEER_COMPLETE));
same("parent.peer.status",PD.status,"PASS_INDEPENDENT_SOURCE_API_SCOPE_ONLY_UNCOMPILED");same("parent.peer.counts",PD.verification.root_counts,{total:3001,passed:3001,failed:0});
for(const record of PP.members){const identity=H.ident(record.body);for(const k of ["bytes","sha256","git_blob"])same("parent.peer.member."+record.path+"."+k,identity[k],record.identity[k]);}
for(const record of PC.members){const identity=H.ident(record.body);for(const k of ["bytes","sha256","git_blob"])same("parent.author.member."+record.role+"."+k,identity[k],record.identity[k]);}
const scope=JSON.parse(I.SCOPE_CORRECTION),ev=JSON.parse(I.SCOPE_EVIDENCE),definition=required("SCOPE_EVIDENCE.first_exit_declaration",ev.literal_evidence.first_exit_declaration);
same("parent.scope.correction_reference",ev.preserved_wording_addendum,H.ident(I.SCOPE_CORRECTION));
const owner=required("SCOPE_EVIDENCE.defining_source",sourceBySHA.get(ev.literal_evidence.defining_source.git_blob)),decl=E.apiDecl(owner,"EightFirstExitData",ev.literal_evidence.defining_source.git_blob);decl.body=clean(decl.body);decl.declaration=clean(decl.declaration);
for(const key of ["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration"])same("parent.scope.definition."+key,decl[key],definition[key]);
same("argument.source",G.source,H.ident(I.SOURCE));same("argument.topics",G.topics.length,32);
for(const field of ["lean","native","host","provider","ref","enumeration"]){same("execution.api."+field,A.execution[field],0);same("execution.supply."+field,S.execution[field],0);}
const failed=checks.filter(x=>!x.pass);
return {schema:"P196.R444.SOURCE_DATA_REPORT.v1",source:H.ident(I.SOURCE),public_inventory:inv(pub),full_inventory:inv(full),total:checks.length,passed:checks.length-failed.length,failed,checks,mathematical_topics:G.topics.length,status:failed.length===0?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"SOURCE_DATA_CHECK_FAILURE",execution:{lean:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
};