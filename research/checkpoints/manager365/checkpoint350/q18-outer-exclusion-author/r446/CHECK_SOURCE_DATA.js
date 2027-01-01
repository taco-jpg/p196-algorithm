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
const main=own("seventeen_high_eighteen_outer_entry_exclusion"),parent=A.original17_parent,publicDecls=A.declarations.filter(d=>!d.header.startsWith("private "));
const pub=P.blocks(I.PUBLIC),full=P.blocks(I.FULL),prior=P.blocks(I.PARENT_FULL);
const inv=bs=>[bs.length,bs.reduce((n,b)=>n+b.args.length,0),bs.filter(b=>/^(?:exact Iff\.rfl|exact rfl|funext\b|constructor\b)/.test(b.proof)).length];
same("inventory.public",inv(pub),[2,33,1]);same("inventory.full",inv(full),[526,5496,307]);same("inventory.parent",inv(prior),[524,5463,306]);
same("inventory.public.metadata",A.counts.public,inv(pub));same("inventory.full.metadata",A.counts.full,inv(full));same("inventory.parent.metadata",A.counts.parent,inv(prior));
same("api.used.count",A.used_contracts.length,146);same("api.own.count",A.declarations.length,8);same("api.private_copies.count",A.copied_private.length,5);
same("full.query.uniqueness",new Set(full.map(b=>b.query)).size,526);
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
same("original17.parent.complete",parent,used("seventeen_high_eighteen_entry_precursor"));
same("original17.parent.source",parent.owner,"27af98de15bcfb245badf99651e72000965417a4");
same("original17.parent.calls",(main.body.match(/seventeen_high_eighteen_entry_precursor\b/g)||[]).length,1);
same("source.imports",[...I.SOURCE.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor"]);
same("source.options",[...I.SOURCE.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]);
check("source.no_unproved_primitives",!/\b(sorry|admit|native_decide|by_contra)\b|\bNat\.find\b|^axiom\b/m.test(R.maskLeanPreservingLength(I.SOURCE)));
check("source.no_port_enumeration",!/\b(decide|interval_cases|fin_cases)\b/.test(R.maskLeanPreservingLength(I.SOURCE)));
const primitive=A.primitive_carry,po=sourceBySHA.get(primitive.source.git_blob);
same("primitive.owner",H.ident(po),primitive.source);same("primitive.span",po.slice(primitive.offset_utf16,primitive.end_utf16),primitive.body);same("primitive.identity",H.ident(primitive.body),primitive.identity);



const proof=own("actual_entry_shared_outer_exclusion"),result=own("SeventeenHighEighteenOuterEntryExclusionData");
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
same("supply.guard_list",S.terminal_guards,["q (s + 1) = 9","carry u (s + 1) = 0","carry v (s + 1) = 1","v (s + 1) = 14","carry r (s + 1) = 1"]);
same("supply.outer_guard_list",S.outer_guards,["carry b s = 1","carry a (s + 1) = 1","carry b (s + 1) = 1","carry a (s + 2) = 0","carry c (s - 1) = 0","carry e s = 1","carry e (L - s) = 0"]);
for(const[id,text]of[
 ["k","∀ k, 6 ≤ k →"],["same_exit","3 + k = i + 2 * count + 1"],
 ["same_walk","HighDirectFlatWalk W P q h p g u v i (3 + k) count →"],
 ["eighteen","q (i + 2 * count) = 18 →"],["regular","q (i + 2 * count + 1) = 9 →"],
 ["Uout","carry u (i + 2 * count + 1) = 0 →"],["Vout","carry v (i + 2 * count + 1) = 1 →"],
 ["Vnext","v (i + 2 * count + 1) = 14 →"],["kappa","carry r (i + 2 * count + 1) = 1 →"],
 ["count1","count = 1 ∧"],["entry_result","HighEighteenEntryPrecursorAt L W P a r u v q h p g (i + 2 * count)"],
 ["bHigh","carry b (i + 2 * count) = 1 →"],["aFirst","carry a (i + 2 * count + 1) = 1 →"],
 ["bFirst","carry b (i + 2 * count + 1) = 1 →"],["aLast","carry a (i + 2 * count + 2) = 0 →"],
 ["cLow","carry c (i + 2 * count - 1) = 0 →"],["eLow","carry e (i + 2 * count) = 1 →"],
 ["eBack","carry e (L - (i + 2 * count)) = 0 → False"]
])check("result."+id,norm(result.body).includes(norm(text)));
for(const[id,text]of[
 ["parent","have retained := seventeen_high_eighteen_entry_precursor"],
 ["same_record","obtain ⟨sameExit, incoming, precursorSupply⟩ := supplied.2 count positive bounded walk eighteen"],
 ["same_one","precursorSupply regularNine uOutZero vOutOne nextVFourteen kappa"],
 ["eight","have eight : 8 ≤ i + 2 * count := by omega"],
 ["same_entry","simpa only [one, Nat.mul_one] using entryAtTwo"],
 ["retention","refine ⟨one, sameEntry, ?_⟩"],
 ["outer","have outer := incoming.2.1"],
 ["joint","have joint := incoming.2.2 regularNine uOutZero vOutOne nextVFourteen kappa"],
 ["local_call","(i + 2 * count) eight sameEntry outer joint bHigh aFirst bFirst aLast cLow eLow eBack"]
])check("main."+id,norm(main.body).includes(norm(text)));
same("main.one_consumer",(main.body.match(/actual_entry_shared_outer_exclusion\b/g)||[]).length,1);
check("main.no_new_transport",!/\b(?:high_ten_to_existing_exit|direct_flat_high_to_existing_exit|Classical\.choose)\b/.test(main.body));
check("main.no_phase_cast",!/\b(?:OneTenPhaseAt|OneFollowingAt|HighEighteenFollowingAt)\b/.test(main.body));
for(const[id,text]of[
 ["entry","(entry : HighEighteenEntryPrecursorAt L W P a r u v q h p g s)"],
 ["outer","(outer : EightSevenOuterIncoming L J c e f)"],
 ["joint","(joint : EighteenJointOuterData L J a b c e f s)"],
 ["bHigh","(bHigh : carry b s = 1)"],
 ["aFirst","(aFirst : carry a (s + 1) = 1)"],
 ["bFirst","(bFirst : carry b (s + 1) = 1)"],
 ["aLast","(aLast : carry a (s + 2) = 0)"],
 ["cLow","(cLow : carry c (s - 1) = 0)"],
 ["eLow","(eLow : carry e s = 1)"],
 ["eBack","(eBack : carry e (L - s) = 0)"]
])check("consumer_binders."+id,norm(proof.binders).includes(norm(text)));
check("consumer.no_supplied_reflection",!proof.binders.includes("folded_carry_transition")&&!proof.binders.includes("actualEarlierBack"));
for(const[id,text]of[
 ["same_entry","rcases entry with"],
 ["same_joint","rcases joint with ⟨sharedC, _earlyE, _lateE, profileSupply⟩"],
 ["profile","have profile := profileSupply bHigh aFirst bFirst aLast cLow eLow eBack"],
 ["C_supplier","rcases earlyC.2.2.1 with ⟨ac, endC, mapC, _cHead⟩"],
 ["B_supplier","rcases earlyB.2.2.1 with ⟨ab, endB, mapB, _bHead⟩"],
 ["outer_supplier","rcases outer with"],
 ["same_zero_tail","rcases zeroTail aFirst bFirst aLast with"],
 ["room","have fullRoom := lateOuter.2.1"],
 ["index1","have firstNext : s - 4 + 1 = s - 3 := by omega"],
 ["index2","have secondNext : s - 3 + 1 = s - 2 := by omega"],
 ["index3","have thirdNext : s - 2 + 1 = s - 1 := by omega"],
 ["B_cut","have bSecondZero : carry b (s - 2) = 0 := by omega"],
 ["B_reflection","have bFirstBackZero : carry b (L - (s - 3)) = 0 := by omega"],
 ["B_cell","actual_ng_cell L b (s - 4) ab endB (by omega)"],
 ["A0","rw [mapB (s - 4) (by omega), earlierA, firstNext, bFirstBackZero] at earlierB"],
 ["B_actual_entry","b (s - 4) = 10 * carry b (s - 3) ∧ carry b (s - 4) = 0 ∧ carry b (L - (s - 4)) = carry b (s - 3)"],
 ["B_first","b (s - 3) + carry b (s - 3) = 4"],
 ["B_second","b (s - 2) = 4 + 5 * carry b (s - 3)"],
 ["A9_modes","rcases bNineModes with sameMode | nineMode"],
 ["C_second_cell","actual_ng_cell L c (s - 2) ac endC (by omega)"],
 ["C_first_cell","actual_ng_cell L c (s - 3) ac endC (by omega)"],
 ["C_second_value","c (s - 2) = 2 + 2 * carry b (s - 3)"],
 ["C_second_low","carry c (s - 2) = carry b (s - 3)"],
 ["C_second_back","carry c (L - (s - 2)) = 0"],
 ["C_first_value","c (s - 3) = 2 + 9 * carry b (s - 3)"],
 ["E_second_cell","actual_ng_cell L e (s - 2) ae endE (by omega)"],
 ["E_first_cell","actual_ng_cell L e (s - 3) ae endE (by omega)"],
 ["E_second_value","e (s - 2) = 11 + carry b (s - 3)"],
 ["E_second_low","carry e (s - 2) = 0"],
 ["E_second_back","carry e (L - (s - 2)) = 1"],
 ["E_first_value","e (s - 3) = 5 * carry b (s - 3)"],
 ["F_second_cell","actual_growing_cell J f (s - 2) af endF (by omega) (by omega)"],
 ["F_first_cell","actual_growing_cell J f (s - 3) af endF (by omega) (by omega)"],
 ["F_delta_cancellation","eSecondProfile, fEarlierValue, fEarlierBack, fPreviousBack"],
 ["F_prior_same_inner","eFirstProfile, fEarlierBack"],
 ["F_same_phase","carry f (s - 2) = carry f (J - (s - 3))"],
 ["F_earlier","folded_carry_transition f J (s - 4) (by omega) af.2.2.2.1"],
 ["F_index","J - 1 - (s - 4) = J - (s - 3)"],
 ["F_true_recurrence","have actualEarlierBack := earlierF.2"]
])check("physical."+id,norm(proof.body).includes(norm(text)));
check("physical.room_before_B",proof.body.indexOf("have fullRoom")<proof.body.indexOf("have earlierB"));
check("physical.F_room_before_map",proof.body.indexOf("fRoom")<proof.body.indexOf("have secondF"));
check("physical.final_recurrence_before_contradiction",proof.body.indexOf("have actualEarlierBack")<proof.body.lastIndexOf("omega"));
check("physical.no_false_Bzero",!proof.body.includes("have bFirstZero"));
check("physical.no_off_nine_inverse",!proof.body.includes("cell_inverse")&&!proof.body.includes("quotient_pair_off_nine"));
check("physical.no_delta_split",!proof.body.includes("by_cases")&&!proof.body.includes("rcases delta"));
same("physical.ng_calls",(proof.body.match(/actual_ng_cell\b/g)||[]).length,5);
same("physical.growing_calls",(proof.body.match(/actual_growing_cell\b/g)||[]).length,2);
same("physical.reflected_calls",(proof.body.match(/folded_carry_transition\b/g)||[]).length,1);
const O=JSON.parse(I.OBSERVATION),K=O.exact_private_correction;
same("history.old_private_identity",H.ident(O.old_private_body),O.old_private_identity);
same("history.old_private_pin",O.old_private_identity.git_blob,"d740039d2e77e71936ae46f46dcabb391eed424d");
same("history.selected_private",O.selected_private_body,proof.declaration);
same("history.selected_identity",H.ident(O.selected_private_body),O.selected_private_identity);
same("history.forward",O.old_private_body.slice(0,K.offset)+K.after+O.old_private_body.slice(K.offset+K.before.length),O.selected_private_body);
same("history.reverse",O.selected_private_body.slice(0,K.offset)+K.before+O.selected_private_body.slice(K.offset+K.after.length),O.old_private_body);
const X=O.counterconfiguration.Cell;
same("history.counter_tuple",X,{x:10,y:0,l:0,h:1,lo:1,bi:0});
check("history.counter_bounds",X.x<=18&&[X.l,X.h,X.lo,X.bi].every(v=>v>=0&&v<=1));
same("history.counter_low",X.lo,Math.floor((X.x+X.l)/10));
same("history.counter_back",X.h,Math.floor((X.x+X.bi)/10));
same("history.counter_emission",X.y+10*(X.lo+X.h),2*X.x+X.l+X.bi);
check("history.counter_refutes_zero",X.lo!==0);
same("history.native",O.native_events,0);
check("scope.raw17_qualified",S.raw17_scope.includes("FirstGReturn/PostReturn are not supplied"));
check("scope.untouched",S.remaining.includes("d1")&&S.remaining.includes("kappa0"));
same("argument.guards",G.assumptions,S.outer_guards);same("argument.remaining",G.remaining,S.remaining);
same("symbolic.source",C.source,H.ident(I.SOURCE));same("symbolic.enumeration",C.enumeration,false);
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
const PA=JSON.parse(I.PARENT_API),PC=JSON.parse(I.PARENT_COMPLETE),PD=JSON.parse(I.PARENT_PEER_DECISION),PR=JSON.parse(I.PARENT_PEER_RECEIPT),PP=JSON.parse(I.PARENT_PEER_COMPLETE),AP=PA.direct_imports[0];
same("parent.peer_pending",A.direct_imports[0].peer_status,"ROOT_REVIEW_PENDING_AT_CONSTRUCTION");
same("parent.source",PA.selected.source,A.direct_imports[0].source);
same("parent.author.complete",H.ident(I.PARENT_COMPLETE),A.direct_imports[0].author_complete);
same("parent.author.receipt",H.ident(I.PARENT_RECEIPT),A.direct_imports[0].author_receipt);
same("ancestor.R444.peer.decision",H.ident(I.PARENT_PEER_DECISION),AP.peer_decision);same("ancestor.R444.peer.complete",H.ident(I.PARENT_PEER_COMPLETE),AP.peer_complete);same("ancestor.R444.peer.receipt",H.ident(I.PARENT_PEER_RECEIPT),AP.peer_receipt);
same("ancestor.R444.peer.source",PD.source,AP.source);same("ancestor.R444.peer.source_complete",PP.selected.source,AP.source);same("ancestor.R444.peer.receipt_complete",PR.complete,H.ident(I.PARENT_PEER_COMPLETE));
same("ancestor.R444.peer.status",PD.status,"PASS_INDEPENDENT_SOURCE_API_SCOPE_ONLY_UNCOMPILED");same("ancestor.R444.peer.counts",PD.verification.root_counts,{total:2907,passed:2907,failed:0});
for(const record of PP.members){const identity=H.ident(record.body);for(const k of ["bytes","sha256","git_blob"])same("ancestor.R444.peer.member."+record.path+"."+k,identity[k],record.identity[k]);}
for(const record of PC.members){const identity=H.ident(record.body);for(const k of ["bytes","sha256","git_blob"])same("parent.author.member."+record.role+"."+k,identity[k],record.identity[k]);}
const scope=JSON.parse(I.SCOPE_CORRECTION),ev=JSON.parse(I.SCOPE_EVIDENCE),definition=required("SCOPE_EVIDENCE.first_exit_declaration",ev.literal_evidence.first_exit_declaration);
same("parent.scope.correction_reference",ev.preserved_wording_addendum,H.ident(I.SCOPE_CORRECTION));
const owner=required("SCOPE_EVIDENCE.defining_source",sourceBySHA.get(ev.literal_evidence.defining_source.git_blob)),decl=E.apiDecl(owner,"EightFirstExitData",ev.literal_evidence.defining_source.git_blob);decl.body=clean(decl.body);decl.declaration=clean(decl.declaration);
for(const key of ["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration"])same("parent.scope.definition."+key,decl[key],definition[key]);
same("argument.source",G.source,H.ident(I.SOURCE));same("argument.topics",G.topics.length,36);
for(const field of ["lean","native","host","provider","ref","enumeration"]){same("execution.api."+field,A.execution[field],0);same("execution.supply."+field,S.execution[field],0);}
const failed=checks.filter(x=>!x.pass);
return {schema:"P196.R446.SOURCE_DATA_REPORT.v1",source:H.ident(I.SOURCE),public_inventory:inv(pub),full_inventory:inv(full),total:checks.length,passed:checks.length-failed.length,failed,checks,mathematical_topics:G.topics.length,status:failed.length===0?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"SOURCE_DATA_CHECK_FAILURE",execution:{lean:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
};