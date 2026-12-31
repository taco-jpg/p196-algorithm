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
const main=own("seventeen_high_eighteen_entry_precursor"),parent=A.original17_parent,publicDecls=A.declarations.filter(d=>!d.header.startsWith("private "));
const pub=P.blocks(I.PUBLIC),full=P.blocks(I.FULL),prior=P.blocks(I.PARENT_FULL);
const inv=bs=>[bs.length,bs.reduce((n,b)=>n+b.args.length,0),bs.filter(b=>/^(?:exact Iff\.rfl|exact rfl|funext\b|constructor\b)/.test(b.proof)).length];
same("inventory.public",inv(pub),[3,45,2]);same("inventory.full",inv(full),[524,5463,306]);same("inventory.parent",inv(prior),[521,5418,304]);
same("inventory.public.metadata",A.counts.public,inv(pub));same("inventory.full.metadata",A.counts.full,inv(full));same("inventory.parent.metadata",A.counts.parent,inv(prior));
same("api.used.count",A.used_contracts.length,143);same("api.own.count",A.declarations.length,10);same("api.private_copies.count",A.copied_private.length,5);
same("full.query.uniqueness",new Set(full.map(b=>b.query)).size,524);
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
same("original17.parent.complete",parent,used("seventeen_high_eighteen_first_count"));
same("original17.parent.source",parent.owner,"1fa0f8698050f29513b6f86196b0aaab511a414a");
same("original17.parent.calls",(main.body.match(/seventeen_high_eighteen_first_count\b/g)||[]).length,1);
same("source.imports",[...I.SOURCE.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology"]);
same("source.options",[...I.SOURCE.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]);
check("source.no_unproved_primitives",!/\b(sorry|admit|native_decide|by_contra)\b|\bNat\.find\b|^axiom\b/m.test(R.maskLeanPreservingLength(I.SOURCE)));
check("source.no_port_enumeration",!/\b(decide|interval_cases|fin_cases)\b/.test(R.maskLeanPreservingLength(I.SOURCE)));
const primitive=A.primitive_carry,po=sourceBySHA.get(primitive.source.git_blob);
same("primitive.owner",H.ident(po),primitive.source);same("primitive.span",po.slice(primitive.offset_utf16,primitive.end_utf16),primitive.body);same("primitive.identity",H.ident(primitive.body),primitive.identity);


const middleProof=own("actual_entry_prior_middle"),precursorProof=own("actual_entry_one_precursor");
const precursor=own("HighEighteenEntryPrecursorAt"),result=own("SeventeenHighEighteenEntryPrecursorData");
for(const donor of A.copied_private){
 const body=required("donor."+donor.name,sourceBySHA.get(donor.owner.git_blob));
 same("donor.owner."+donor.name,H.ident(body),donor.owner);
 same("donor.literal."+donor.name,clean(E.apiDecl(body,donor.name,donor.owner.git_blob).declaration),donor.declaration);
 same("donor.selected."+donor.name,own(donor.name).declaration,donor.declaration);
}
same("supply.parent",S.original17.parent,parent);same("supply.selected",S.original17.selected,main);
same("supply.whole_predicates",S.new_predicates,[precursor,result]);
same("supply.system",S.same_context.system,used("EightEntrySystem"));
same("supply.rows",S.same_context.rows,["a","r","u","v","q","h","p","g","b","c","e","f"]);
same("supply.widths",S.same_context.widths,["L","W","P","J"]);
same("supply.parent_data",S.chronology.parent_data,used("SeventeenHighEighteenFirstCountData"));
same("supply.walk",S.chronology.high_walk,used("HighDirectFlatWalk"));
for(const [key,name]of[["high","HighDirectFlatUVTenAt"],["middle","HighDirectFlatUVMiddleAt"],["R","EighteenZeroRPortsAt"],["A","EighteenHighAProfileAt"],["full_outer","HighEighteenSharedOuterAt"]])same("supply."+key,S.actual_inputs[key],used(name));
same("supply.guard_list",S.terminal_guards,["q(s+1)=9","carry u(s+1)=0","carry v(s+1)=1","v(s+1)=14","carry r(s+1)=1"]);
same("consumer.full_contract",S.consumer_boundary.owner,used("OneTenPhaseAt"));
check("consumer.requires_q10",norm(used("OneTenPhaseAt").body).includes("q i = 10"));
check("consumer.not_applied",!precursorProof.body.includes("OneTenPhaseAt"));
check("consumer.inherited_assertion",prior.some(b=>b.query===used("OneTenPhaseAt").qualified));
same("scope.no_fresh_occurrence",S.chronology.no_new_transport_or_occurrence,true);
for(const [id,text]of[
 ["same_system_first","EightEntrySystem L W P a r u v q h p g ∧"],
 ["entry_high","HighDirectFlatUVTenAt W P q h p g u v (s - 2)"],
 ["middle","HighDirectFlatUVMiddleAt W P q h p g u v (s - 3)"],
 ["middleQ","q (s - 3) = 17"],["middleR","r (s - 3) = 8"],
 ["precursorQ","q (s - 4) = 1"],["precursorR","r (s - 4) = 9"],
 ["precursorU","u (s - 4) = 9"],["precursorV","v (s - 4) = 0"],
 ["precursorA","a (s - 4) = 0"],["farA","a (s - 5) = 9 ∨ a (s - 5) = 18"],
 ["Rin","carry r (s - 4) = 1"],["Rback","carry r (W - (s - 4)) = 0"],
 ["Uin","carry u (s - 4) = 1"],["Vin","carry v (s - 4) = 0"],
 ["Uback","carry u (W - (s - 4)) = 1"],["Vback","carry v (W - (s - 4)) = 0"],
 ["Qout","carry q (s - 3) = 0"],["Qback","carry q (W - (s - 4)) = 0"]
])check("precursor."+id,norm(precursor.body).includes(norm(text)));
check("precursor.system_first",norm(precursor.body).startsWith("EightEntrySystem L W P a r u v q h p g ∧"));
for(const[id,text]of[
 ["k","∀ k, 6 ≤ k →"],["same_exit","3 + k = i + 2 * count + 1"],
 ["same_walk","HighDirectFlatWalk W P q h p g u v i (3 + k) count →"],
 ["eighteen","q (i + 2 * count) = 18 →"],["regular","q (i + 2 * count + 1) = 9 →"],
 ["Uout","carry u (i + 2 * count + 1) = 0 →"],["Vout","carry v (i + 2 * count + 1) = 1 →"],
 ["Vnext","v (i + 2 * count + 1) = 14 →"],["kappa","carry r (i + 2 * count + 1) = 1 →"],
 ["count1","count = 1 ∧"],["entry_result","HighEighteenEntryPrecursorAt L W P a r u v q h p g (i + 2)"]
])check("result."+id,norm(result.body).includes(norm(text)));
for(const[id,text]of[
 ["parent","have retained := seventeen_high_eighteen_first_count"],
 ["same_record","obtain ⟨sameExit, incoming, onlyOne⟩ := supplied.2 count positive bounded walk eighteen"],
 ["same_one","have one := (onlyOne regularNine uOutZero vOutOne nextVFourteen kappa).1"],
 ["eight","have eight : 8 ≤ i + 2 * count := by omega"],
 ["room","have room := shared.2.2.1.2.1"],
 ["prior_nine","have priorNine := before (i + 2 * count - 6) (by omega)"],
 ["prior_index","3 + (i + 2 * count - 6) = i + 2 * count - 3"],
 ["same_actual","system eight room rPorts aPorts kappa lastStep.1 priorNine"],
 ["entry_rewrite","simpa only [one, Nat.mul_one] using precursor"]
])check("main."+id,norm(main.body).includes(norm(text)));
check("main.room_before_before",main.body.indexOf("have eight")<main.body.indexOf("have priorNine"));
same("main.one_local_consumer",(main.body.match(/actual_entry_one_precursor\b/g)||[]).length,1);
check("main.no_new_transport",!/\b(?:high_ten_to_existing_exit|direct_flat_high_to_existing_exit|Classical\.choose)\b/.test(main.body));
for(const[id,text]of[
 ["actual_context","rcases system with"],
 ["true_U","actual_ng_cell W u (s - 3) au endU (by omega)"],
 ["true_V","actual_ng_cell W v (s - 3) av endV (by omega)"],
 ["R_range","r (s - 3) = 8 ∨ r (s - 3) = 9"],
 ["R9_U9","have uNine : u (s - 3) = 9 := by omega"],
 ["R9_V0","have vZero : v (s - 3) = 0 := by omega"],
 ["A_zero","have olderAZero : a (s - 4) = 0 := by omega"],
 ["Q_lower","have previousQLarge : 11 ≤ q (s - 3) := by omega"],
 ["Q_current_map","actual_growing_cell W q (s - 2) aq endQ (by omega) (by omega)"],
 ["Q_current_recurrence","folded_carry_transition q W (s - 3) (by omega) aq.2.2.2.1"],
 ["Q17","have previousQSeventeen : q (s - 3) = 17 := by omega"],
 ["V18","have previousVEighteen : v (s - 3) = 18 := by omega"],
 ["V0in","have previousVIn : carry v (s - 3) = 0 := by omega"],
 ["U18","have previousUEighteen : u (s - 3) = 18 := by omega"],
 ["U1in","have previousUIn : carry u (s - 3) = 1 := by omega"],
 ["Q_prior_map","actual_growing_cell W q (s - 3) aq endQ (by omega) (by omega)"],
 ["Q_far_recurrence","folded_carry_transition q W (s - 4) (by omega) aq.2.2.2.1"],
 ["H_lower","have previousHLower : 7 ≤ h (s - 3) := by omega"],
 ["supplied_G9","have previousG : g (s - 3) = 9 := priorNine.1.1.1"],
 ["true_H","actual_ng_cell P h (s - 3) ah endH (by omega)"],
 ["true_P","actual_ng_cell P p (s - 3) ap endP (by omega)"],
 ["H9","have previousHNine : h (s - 3) = 9 := by omega"],
 ["P9","have previousPNine : p (s - 3) = 9 := by omega"],
 ["middle_full","unfold HighDirectFlatUVMiddleAt"],
 ["middle_correlation","previousUBack, previousVBack, currentUIn, currentVIn, Or.inr"]
])check("middle."+id,norm(middleProof.body).includes(norm(text)));
check("middle.alias_bound_before_Q17",middleProof.body.indexOf("have previousQLarge")<middleProof.body.indexOf("have previousQSeventeen"));
check("middle.no_non9_inverse",!middleProof.body.includes("cell_inverse")&&!middleProof.body.includes("quotient_pair_off_nine"));
for(const[id,text]of[
 ["system_retained","have sameSystem := system"],
 ["middle_once","have prior := actual_entry_prior_middle"],
 ["Q_range","have olderQRange : q (s - 4) = 1 ∨ q (s - 4) = 10 := by omega"],
 ["A_true_far","folded_carry_transition a L (s - 5) (by omega) aa.2.2.2.1"],
 ["A_far_bound","have farBound := aa.2.2.1 (s - 5) (by omega)"],
 ["R_upper","have olderRSmall : r (s - 4) ≤ 10 := by omega"],
 ["R_actual","actual_ng_cell W r (s - 4) ar endR (by omega)"],
 ["U_actual","actual_ng_cell W u (s - 4) au endU (by omega)"],
 ["V_actual","actual_ng_cell W v (s - 4) av endV (by omega)"],
 ["ten_V4","have vFour : v (s - 4) = 4 := by omega"],
 ["ten_U11","have uEleven : u (s - 4) = 11 := by omega"],
 ["ten_R15","have rFifteen : r (s - 4) = 15 := by omega"],
 ["Q1","have olderQOne : q (s - 4) = 1 := by"],
 ["V0","have olderVZero : v (s - 4) = 0 := by omega"],
 ["U9","have olderUNine : u (s - 4) = 9 := by omega"],
 ["R9","have olderRNine : r (s - 4) = 9 := by omega"],
 ["farA","have farA : a (s - 5) = 9 ∨ a (s - 5) = 18 := by omega"],
 ["whole_return","exact ⟨sameSystem, current, middle, previousQSeventeen, previousREight"]
])check("earlier."+id,norm(precursorProof.body).includes(norm(text)));
same("earlier.one_middle_call",(precursorProof.body.match(/actual_entry_prior_middle\b/g)||[]).length,1);
check("scope.no_new_minimality",!norm(main.binders).includes("minimal"));
check("scope.delta_retained",S.remaining.delta.includes("Both actual F delta"));
check("scope.E_retained",S.remaining.E.includes("All E inlet"));
check("scope.raw17_qualified",S.raw17_scope.includes("No FirstGReturn/PostReturn"));
same("argument.binders",G.assumptions,main.binders);same("argument.remaining",G.remaining,S.remaining);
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
const PA=JSON.parse(I.PARENT_API),PC=JSON.parse(I.PARENT_COMPLETE),PD=JSON.parse(I.PARENT_PEER_DECISION),PR=JSON.parse(I.PARENT_PEER_RECEIPT),PP=JSON.parse(I.PARENT_PEER_COMPLETE);
same("parent.source",PA.selected.source,A.direct_imports[0].source);
same("parent.author.complete",H.ident(I.PARENT_COMPLETE),A.direct_imports[0].author_complete);
same("parent.author.receipt",H.ident(I.PARENT_RECEIPT),A.direct_imports[0].author_receipt);
same("parent.peer.decision",H.ident(I.PARENT_PEER_DECISION),A.direct_imports[0].peer_decision);same("parent.peer.complete",H.ident(I.PARENT_PEER_COMPLETE),A.direct_imports[0].peer_complete);same("parent.peer.receipt",H.ident(I.PARENT_PEER_RECEIPT),A.direct_imports[0].peer_receipt);
same("parent.peer.source",PD.source,A.direct_imports[0].source);same("parent.peer.source_complete",PP.selected.source,A.direct_imports[0].source);same("parent.peer.receipt_complete",PR.complete,H.ident(I.PARENT_PEER_COMPLETE));
same("parent.peer.status",PD.status,"PASS_INDEPENDENT_SOURCE_API_SCOPE_ONLY_UNCOMPILED");same("parent.peer.counts",PD.verification.root_counts,{total:2907,passed:2907,failed:0});
for(const record of PP.members){const identity=H.ident(record.body);for(const k of ["bytes","sha256","git_blob"])same("parent.peer.member."+record.path+"."+k,identity[k],record.identity[k]);}
for(const record of PC.members){const identity=H.ident(record.body);for(const k of ["bytes","sha256","git_blob"])same("parent.author.member."+record.role+"."+k,identity[k],record.identity[k]);}
const scope=JSON.parse(I.SCOPE_CORRECTION),ev=JSON.parse(I.SCOPE_EVIDENCE),definition=required("SCOPE_EVIDENCE.first_exit_declaration",ev.literal_evidence.first_exit_declaration);
same("parent.scope.correction_reference",ev.preserved_wording_addendum,H.ident(I.SCOPE_CORRECTION));
const owner=required("SCOPE_EVIDENCE.defining_source",sourceBySHA.get(ev.literal_evidence.defining_source.git_blob)),decl=E.apiDecl(owner,"EightFirstExitData",ev.literal_evidence.defining_source.git_blob);decl.body=clean(decl.body);decl.declaration=clean(decl.declaration);
for(const key of ["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration"])same("parent.scope.definition."+key,decl[key],definition[key]);
same("argument.source",G.source,H.ident(I.SOURCE));same("argument.topics",G.topics.length,36);
for(const field of ["lean","native","host","provider","ref","enumeration"]){same("execution.api."+field,A.execution[field],0);same("execution.supply."+field,S.execution[field],0);}
const failed=checks.filter(x=>!x.pass);
return {schema:"P196.R445.SOURCE_DATA_REPORT.v1",source:H.ident(I.SOURCE),public_inventory:inv(pub),full_inventory:inv(full),total:checks.length,passed:checks.length-failed.length,failed,checks,mathematical_topics:G.topics.length,status:failed.length===0?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"SOURCE_DATA_CHECK_FAILURE",execution:{lean:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
};