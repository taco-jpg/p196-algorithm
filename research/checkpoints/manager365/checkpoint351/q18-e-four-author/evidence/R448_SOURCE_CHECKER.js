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
const main=own("seventeen_high_eighteen_outer_four_entry"),parent=A.original17_parent,publicDecls=A.declarations.filter(d=>!d.header.startsWith("private "));
const pub=P.blocks(I.PUBLIC),full=P.blocks(I.FULL),prior=P.blocks(I.PARENT_FULL);
const inv=bs=>[bs.length,bs.reduce((n,b)=>n+b.args.length,0),bs.filter(b=>/^(?:exact Iff\.rfl|exact rfl|funext\b|constructor\b)/.test(b.proof)).length];
same("inventory.public",inv(pub),[2,33,1]);same("inventory.full",inv(full),[530,5562,309]);same("inventory.parent",inv(prior),[528,5529,308]);
same("inventory.public.metadata",A.counts.public,inv(pub));same("inventory.full.metadata",A.counts.full,inv(full));same("inventory.parent.metadata",A.counts.parent,inv(prior));
same("api.used.count",A.used_contracts.length,150);same("api.own.count",A.declarations.length,8);same("api.private_copies.count",A.copied_private.length,5);
same("full.query.uniqueness",new Set(full.map(b=>b.query)).size,530);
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
same("original17.parent.complete",parent,used("seventeen_high_eighteen_outer_carry_zero"));
same("original17.parent.source",parent.owner,"c3f5efc1fb1111eb2a0cc908a57aa9791c4ef21a");
same("original17.parent.calls",(main.body.match(/seventeen_high_eighteen_outer_carry_zero\b/g)||[]).length,1);
same("source.imports",[...I.SOURCE.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero"]);
same("source.options",[...I.SOURCE.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]);
check("source.no_unproved_primitives",!/\b(sorry|admit|native_decide|by_contra)\b|\bNat\.find\b|^axiom\b/m.test(R.maskLeanPreservingLength(I.SOURCE)));
check("source.no_port_enumeration",!/\b(decide|interval_cases|fin_cases)\b/.test(R.maskLeanPreservingLength(I.SOURCE)));
const primitive=A.primitive_carry,po=sourceBySHA.get(primitive.source.git_blob);
same("primitive.owner",H.ident(po),primitive.source);same("primitive.span",po.slice(primitive.offset_utf16,primitive.end_utf16),primitive.body);same("primitive.identity",H.ident(primitive.body),primitive.identity);



const proof=own("actual_entry_outer_zero_zero_normal_exclusion"),result=own("SeventeenHighEighteenOuterFourEntryData");
for(const donor of A.copied_private){
 const body=required("donor."+donor.name,sourceBySHA.get(donor.owner.git_blob));
 same("donor.owner."+donor.name,H.ident(body),donor.owner);
 same("donor.literal."+donor.name,clean(E.apiDecl(body,donor.name,donor.owner.git_blob).declaration),donor.declaration);
 same("donor.selected."+donor.name,own(donor.name).declaration,donor.declaration);
}
same("supply.parent",S.original17.parent,parent);same("supply.selected",S.original17.selected,main);
same("supply.whole_predicates",S.new_predicates,[result]);
same("supply.rows",S.same_context.word_variables,["a","r","u","v","q","h","p","g","b","c","e","f"]);
same("supply.widths",S.same_context.widths,["L","W","P","J"]);
same("supply.terminal",S.terminal_guards,["q (s + 1) = 9","carry u (s + 1) = 0","carry v (s + 1) = 1","v (s + 1) = 14","carry r (s + 1) = 1"]);
same("supply.first_five",S.outer_guards,["carry b s = 1","carry a (s + 1) = 1","carry b (s + 1) = 1","carry a (s + 2) = 0","carry c (s - 1) = 0"]);
same("scope.t_actual_carry",S.actual_parameter.term,"carry b (s - 3)");
same("scope.t_not_coefficient",S.actual_parameter.not_a_coefficient,true);
same("scope.B_value",S.actual_parameter.coefficient_relation,"b (s - 3) + t = 4");
same("symbolic.t_actual_carry",C.actual_terms.t,"carry b (s - 3)");
const has=(group,body,items)=>{for(const[id,text]of items)check(group+"."+id,norm(body).includes(norm(text)));};
has("result",result.body,[
["k","∀ k, 6 ≤ k →"],["same_exit","3 + k = i + 2 * count + 1"],
["walk","HighDirectFlatWalk W P q h p g u v i (3 + k) count →"],
["Q18","q (i + 2 * count) = 18 →"],["Q9","q (i + 2 * count + 1) = 9 →"],
["U0","carry u (i + 2 * count + 1) = 0 →"],["V1","carry v (i + 2 * count + 1) = 1 →"],
["V14","v (i + 2 * count + 1) = 14 →"],["kappa","carry r (i + 2 * count + 1) = 1 →"],
["count1","count = 1 ∧"],["whole_entry","HighEighteenEntryPrecursorAt L W P a r u v q h p g (i + 2 * count)"],
["bHigh","carry b (i + 2 * count) = 1 →"],["aFirst","carry a (i + 2 * count + 1) = 1 →"],
["bFirst","carry b (i + 2 * count + 1) = 1 →"],["aLast","carry a (i + 2 * count + 2) = 0 →"],
["cLow","carry c (i + 2 * count - 1) = 0 →"],
["E0","carry e (i + 2 * count) = 0 ∧"],
["E_value","e (i + 2 * count) = 4 + 10 * carry e (L - (i + 2 * count))"],
["E_out","carry e (i + 2 * count + 1) = carry e (L - (i + 2 * count))"],
["E_inner","carry e (L - (i + 2 * count + 1)) = 0"]]);
check("result.no_extra_E_antecedent",!norm(result.body).includes("carry e (i + 2 * count) = 1 →"));

has("new_result",result.body,[
["guarded_t_one","carry e (L - (i + 2 * count)) = 0 → carry b (i + 2 * count - 3) = 1"],
["whole_previous_profile","carry e (L - (i + 2 * count + 1)) = 0 ∧"]]);
has("main",main.body,[
["parent","have retained := seventeen_high_eighteen_outer_carry_zero"],
["same_record","obtain ⟨sameExit, incoming, precursorSupply⟩ := supplied.2 count positive bounded walk eighteen"],
["same_entry","obtain ⟨one, sameEntry, zeroSupply⟩ := precursorSupply regularNine uOutZero vOutOne nextVFourteen kappa"],
["five","intro bHigh aFirst bFirst aLast cLow"],
["profile","have profile := zeroSupply bHigh aFirst bFirst aLast cLow"],
["whole_profile","refine ⟨profile.1, profile.2.1, profile.2.2.1, profile.2.2.2, ?_⟩"],
["conditional","intro backZero"],["eight","have eight : 8 ≤ i + 2 * count := by omega"],
["outer","have outer := incoming.2.1"],
["joint","have joint := incoming.2.2 regularNine uOutZero vOutOne nextVFourteen kappa"],
["actual_bit","have tBound := joint.1.1.2.2.2.1"],
["bit_split","by_cases tZero : carry b (i + 2 * count - 3) = 0"],
["same_consumer","(i + 2 * count) eight sameEntry outer joint bHigh aFirst bFirst aLast cLow profile.1 backZero tZero"]]);
same("main.consumer_once",(main.body.match(/actual_entry_outer_zero_zero_normal_exclusion\b/g)||[]).length,1);
check("main.no_new_transport",!/\b(?:high_ten_to_existing_exit|direct_flat_high_to_existing_exit|Classical\.choose)\b/.test(main.body));
check("main.no_phase_cast",!/\b(?:OneTenPhaseAt|OneFollowingAt|HighEighteenFollowingAt)\b/.test(main.body));
has("private.binders",proof.binders,[
["entry","(entry : HighEighteenEntryPrecursorAt L W P a r u v q h p g s)"],
["outer","(outer : EightSevenOuterIncoming L J c e f)"],
["joint","(joint : EighteenJointOuterData L J a b c e f s)"],
["cLow","(cLow : carry c (s - 1) = 0)"],["E0","(eLow : carry e s = 0)"],
["Eback0","(eBack : carry e (L - s) = 0)"],["t0","(tZero : carry b (s - 3) = 0)"]]);
check("private.no_new_far_A_or_F_premise",!proof.binders.includes("farA")&&!proof.binders.includes("actualPriorBack")&&!proof.binders.includes("folded_carry_transition"));
has("physical",proof.body,[
["original_far_A","_qEarlier, _rEarlier, _uEarlier, _vEarlier, earlierA, farA,"],
["same_joint","rcases joint with ⟨sharedC, _earlyE, lateOuter, _profileSupply⟩"],
["B0","have bEarlierZero : b (s - 4) = 0 := by omega"],
["B0cuts","have bEarlierLowZero : carry b (s - 4) = 0 := by omega"],
["B0back","have bEarlierBackZero : carry b (L - (s - 4)) = 0 := by omega"],
["C2","have cFirstTwo : c (s - 3) = 2 := by omega"],
["C0","have cEarlierZero : c (s - 4) = 0 := by omega"],
["farB","actual_ng_cell L b (s - 5) ab endB (by omega)"],
["farA_consumed","rcases farA with nine | eighteen"],
["farB_values","b (s - 5) = 4 ∨ b (s - 5) = 9"],
["farC","actual_ng_cell L c (s - 5) ac endC (by omega)"],
["farC_values","c (s - 5) = 2 ∨ c (s - 5) = 4"],
["Eprev","actual_ng_cell L e (s - 1) ae endE (by omega)"],
["Esecond","e (s - 2) = 11"],["Efirst","e (s - 3) = 0"],
["Eearlier","e (s - 4) = 10"],["Efar","e (s - 5) ≤ 1"],
["Efar_both","rcases farCValues with two | four"],
["Froom","have allFRoom : s - 2 < J := by omega"],
["Ffar","actual_growing_cell J f (s - 5) af endF farPositive (by omega)"],
["Fearlier","actual_growing_cell J f (s - 4) af endF (by omega) (by omega)"],
["Ffirst","actual_growing_cell J f (s - 3) af endF (by omega) (by omega)"],
["Fsecond","actual_growing_cell J f (s - 2) af endF (by omega) allFRoom"],
["small","f (s - 3) + carry f (s - 3) ≤ 10 * carry f (s - 2)"],
["large","2 + 10 * carry f (J - (s - 3)) ≤ f (s - 3) + carry f (J - (s - 2))"],
["F9","f (s - 3) = 9 ∧ carry f (s - 3) = 1 ∧ carry f (s - 2) = 1 ∧ carry f (J - (s - 3)) = 0 ∧ carry f (J - (s - 2)) = 0"],
["F10","f (s - 4) = 10"],
["F18","f (s - 5) = 18 ∧ carry f (s - 4) = 1 ∧ carry f (J - (s - 5)) = 1"],
["prior_room","have priorRoom : s - 6 < J := by omega"],
["prior_reflection","folded_carry_transition f J (s - 6) priorRoom af.2.2.2.1"],
["prior_index","J - 1 - (s - 6) = J - (s - 5)"],
["same_recurrence","have actualPriorBack := priorF.2"]]);
same("physical.ng_count",(proof.body.match(/actual_ng_cell\b/g)||[]).length,11);
same("physical.growing_count",(proof.body.match(/actual_growing_cell\b/g)||[]).length,4);
same("physical.reflection_count",(proof.body.match(/folded_carry_transition\b/g)||[]).length,1);
check("physical.room_before_maps",proof.body.indexOf("have fullRoom")<proof.body.indexOf("have earlierB")&&proof.body.indexOf("have allFRoom")<proof.body.indexOf("have farF")&&proof.body.indexOf("have priorRoom")<proof.body.indexOf("have priorF"));
check("physical.crossing_order",proof.body.indexOf("have smallOrdinary")<proof.body.indexOf("have crossing")&&proof.body.indexOf("have largeReflected")<proof.body.indexOf("have crossing")&&proof.body.indexOf("have crossing")<proof.body.indexOf("have farProfile"));
check("physical.no_off_nine_inverse",!proof.body.includes("cell_inverse")&&!proof.body.includes("quotient_pair_off_nine"));
check("physical.no_free_bit_enumeration",!proof.body.includes("interval_cases")&&!proof.body.includes("fin_cases"));
const bc=V.shared_BC_block,bcOwner=required("BC.owner",sourceBySHA.get(bc.owner.git_blob)),ownerProof=clean(E.apiDecl(bcOwner,bc.owner_declaration,bc.owner.git_blob).declaration);
same("BC.owner_identity",H.ident(bcOwner),bc.owner);
same("BC.original_span",ownerProof.slice(ownerProof.indexOf(bc.start_marker),ownerProof.indexOf(bc.old_end_marker)),bc.body);
same("BC.selected_span",proof.declaration.slice(proof.declaration.indexOf(bc.start_marker),proof.declaration.indexOf(bc.new_end_marker)),bc.body);
same("BC.identity",H.ident(bc.body),bc.identity);
same("argument.guards",G.assumptions,S.outer_guards);same("argument.remaining",G.remaining,S.remaining);
same("symbolic.source",C.source,H.ident(I.SOURCE));same("symbolic.enumeration",C.enumeration,false);
check("scope.raw17",S.raw17_scope.includes("FirstGReturn/PostReturn are not supplied"));
check("scope.B0_open",S.open_consumer.guard_failure==="carry b s = 0"&&S.open_consumer.obstruction.includes("requires carry b s=1"));
check("scope.no_whole_kappa_exclusion",S.remaining.includes("kappa0")&&S.remaining.includes("other first-five guard failures"));


const later=JSON.parse(I.LATER_PARENT_PEER),qualification=JSON.parse(I.HANDOFF_CORRECTION);
same("later.peer.selected_source",later.selected_source,H.ident(I.SOURCE));
same("later.peer.R446_source",later.source,JSON.parse(I.PARENT_API).direct_imports[0].source);
same("later.peer.members",later.verification.whole_members_rehashed,10);
same("qualification.preserved_parent_source",qualification.source,A.direct_imports[0].source);
same("qualification.actual_t",qualification.corrected_parameter.t,"carry b (s - 3)");
same("qualification.coefficient",qualification.corrected_parameter.coefficient_relation,"b (s - 3) + carry b (s - 3) = 4");
same("qualification.source_unchanged",qualification.source_or_audit_changed,false);
same("qualification.first_five",qualification.unchanged_scope.first_five_guards,S.outer_guards);
same("qualification.terminal",qualification.unchanged_scope.terminal_guards,S.terminal_guards);
same("argument.conditional_guard",G.additional_conditional_guard,"carry e (L - s) = 0");
check("scope.E14_open",S.remaining.includes("E reflected1/E14"));
check("scope.E4_t1_open",S.surviving_profile.includes("t=1"));
function polynomial(x){
 if(typeof x==="number")return {"":x};
 if(typeof x==="string")return {[x]:1};
 const[op,...args]=x;
 if(op==="mul"){const[factor,child]=args;if(typeof factor!=="number")throw Error("nonlinear certificate");return Object.fromEntries(Object.entries(polynomial(child)).map(([k,v])=>[k,factor*v]));}
 if(op!=="add"&&op!=="sub")throw Error("unknown certificate operation");
 const out={};args.forEach((child,i)=>{const sign=op==="sub"&&i>0?-1:1;for(const[k,v]of Object.entries(polynomial(child)))out[k]=(out[k]||0)+sign*v;});return out;
}
const canonical=p=>Object.fromEntries(Object.entries(p).filter(([,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));
same("symbolic.identity_count",C.identities.length,10);
for(const id of C.identities)same("symbolic."+id.id,canonical(polynomial(id.left)),canonical(polynomial(id.right)));
const PA=JSON.parse(I.PARENT_API),PC=JSON.parse(I.PARENT_COMPLETE),PD=JSON.parse(I.PARENT_PEER_DECISION),PR=JSON.parse(I.PARENT_PEER_RECEIPT),PP=JSON.parse(I.PARENT_PEER_COMPLETE),AP=JSON.parse(I.LATER_PARENT_PEER);
same("parent.peer_pending",A.direct_imports[0].peer_status,"INDEPENDENT_REVIEW_NOT_RECEIVED_AT_CONSTRUCTION");
same("parent.source",PA.selected.source,A.direct_imports[0].source);
same("parent.author.complete",H.ident(I.PARENT_COMPLETE),A.direct_imports[0].author_complete);
same("parent.author.receipt",H.ident(I.PARENT_RECEIPT),A.direct_imports[0].author_receipt);
same("ancestor.R446.peer.decision",H.ident(I.PARENT_PEER_DECISION),AP.peer_decision);same("ancestor.R446.peer.complete",H.ident(I.PARENT_PEER_COMPLETE),AP.peer_complete);same("ancestor.R446.peer.receipt",H.ident(I.PARENT_PEER_RECEIPT),AP.peer_receipt);
same("ancestor.R446.peer.source",PD.source,AP.source);same("ancestor.R446.peer.source_complete",PP.selected.source,AP.source);same("ancestor.R446.peer.receipt_complete",PR.complete,H.ident(I.PARENT_PEER_COMPLETE));
same("ancestor.R446.peer.status",PD.status,"PASS_INDEPENDENT_SOURCE_API_SCOPE_ONLY_UNCOMPILED");same("ancestor.R446.peer.counts",PD.verification.root_counts,{total:3066,passed:3066,failed:0,byte_exact:true});
for(const record of PP.members){const identity=H.ident(record.body);for(const k of ["bytes","sha256","git_blob"])same("ancestor.R446.peer.member."+record.path+"."+k,identity[k],record.identity[k]);}
for(const record of PC.members){const identity=H.ident(record.body);for(const k of ["bytes","sha256","git_blob"])same("parent.author.member."+record.role+"."+k,identity[k],record.identity[k]);}
const scope=JSON.parse(I.SCOPE_CORRECTION),ev=JSON.parse(I.SCOPE_EVIDENCE),definition=required("SCOPE_EVIDENCE.first_exit_declaration",ev.literal_evidence.first_exit_declaration);
same("parent.scope.correction_reference",ev.preserved_wording_addendum,H.ident(I.SCOPE_CORRECTION));
const owner=required("SCOPE_EVIDENCE.defining_source",sourceBySHA.get(ev.literal_evidence.defining_source.git_blob)),decl=E.apiDecl(owner,"EightFirstExitData",ev.literal_evidence.defining_source.git_blob);decl.body=clean(decl.body);decl.declaration=clean(decl.declaration);
for(const key of ["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration"])same("parent.scope.definition."+key,decl[key],definition[key]);
same("argument.source",G.source,H.ident(I.SOURCE));same("argument.topics",G.topics.length,38);
for(const field of ["lean","native","host","provider","ref","enumeration"]){same("execution.api."+field,A.execution[field],0);same("execution.supply."+field,S.execution[field],0);}
const failed=checks.filter(x=>!x.pass);
return {schema:"P196.R448.SOURCE_DATA_REPORT.v1",source:H.ident(I.SOURCE),public_inventory:inv(pub),full_inventory:inv(full),total:checks.length,passed:checks.length-failed.length,failed,checks,mathematical_topics:G.topics.length,status:failed.length===0?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"SOURCE_DATA_CHECK_FAILURE",execution:{lean:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
};