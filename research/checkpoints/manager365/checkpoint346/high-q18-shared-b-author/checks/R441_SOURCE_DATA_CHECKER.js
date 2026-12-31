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
const main=own("seventeen_high_eighteen_shared_b"),parent=A.original17_parent,publicDecls=A.declarations.filter(d=>!d.header.startsWith("private "));
const pub=P.blocks(I.PUBLIC),full=P.blocks(I.FULL),prior=P.blocks(I.PARENT_FULL);
const inv=bs=>[bs.length,bs.reduce((n,b)=>n+b.args.length,0),bs.filter(b=>/^(?:exact Iff\.rfl|exact rfl|funext\b|constructor\b)/.test(b.proof)).length];
same("inventory.public",inv(pub),[4,46,3]);same("inventory.full",inv(full),[508,5262,294]);same("inventory.parent",inv(prior),[504,5216,291]);
same("inventory.public.metadata",A.counts.public,inv(pub));same("inventory.full.metadata",A.counts.full,inv(full));same("inventory.parent.metadata",A.counts.parent,inv(prior));
same("api.used.count",A.used_contracts.length,125);same("api.own.count",A.declarations.length,7);same("api.private_copies",A.copied_private,[]);
same("full.query.uniqueness",new Set(full.map(b=>b.query)).size,508);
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
same("original17.parent.complete",parent,used("seventeen_high_eighteen_zero_incoming"));
same("original17.parent.source",parent.owner,"da6dc69967e3e8d3099cfd5393cea2c99cfe07d1");
same("original17.parent.calls",(main.body.match(/seventeen_high_eighteen_zero_incoming\b/g)||[]).length,1);
same("source.imports",[...I.SOURCE.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry"]);
same("source.options",[...I.SOURCE.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]);
check("source.no_unproved_primitives",!/\b(sorry|admit|native_decide|by_contra)\b|\bNat\.find\b|^axiom\b/m.test(R.maskLeanPreservingLength(I.SOURCE)));
check("source.no_port_enumeration",!/\b(decide|interval_cases|fin_cases)\b/.test(R.maskLeanPreservingLength(I.SOURCE)));
const primitive=A.primitive_carry,po=sourceBySHA.get(primitive.source.git_blob);
same("primitive.owner",H.ident(po),primitive.source);same("primitive.span",po.slice(primitive.offset_utf16,primitive.end_utf16),primitive.body);same("primitive.identity",H.ident(primitive.body),primitive.identity);


const scalar=own("joint_shared_b_profile"),actual=own("actual_shared_b_profile"),local=own("actual_shared_b_from_incoming"),profile=own("EighteenJointBData"),at=own("HighEighteenSharedBAt"),data=own("SeventeenHighEighteenSharedBData");
const contains=(tag,body,rows)=>{for(const[id,s]of rows)check(tag+"."+id,body.includes(s));};
same("scalar.complete_result",norm(scalar.type),norm(V.scalar_to_actual.scalar_result));
const substituted=V.scalar_to_actual.scalar_result.replace(/\b(x[0-4]|l[0-5]|h[0-5]|c[45])\b/g,m=>"("+V.scalar_to_actual.actual_substitution[m]+")");
const projected="def EighteenJointBData (L : Nat) (a b : Nat → Nat) (s : Nat) : Prop :=\n  EighteenHighAProfileAt L a s ∧\n  ActualBInverseWindow L a b (s - 2) ∧ ActualBInverseWindow L a b s ∧\n"+substituted+"\n";
same("scalar.actual_definition",projected,V.scalar_to_actual.actual_definition);same("scalar.selected_actual_definition",clean(projected),profile.declaration);
same("scalar.substitution_count",Object.keys(V.scalar_to_actual.actual_substitution).length,19);
same("scalar.substitution_supply",V.scalar_to_actual.actual_substitution,S.actual_substitution);
same("scalar.substitution_symbolic",V.scalar_to_actual.actual_substitution,C.actual_substitution);
contains("scalar.cells",scalar.binders,[
 ["8","NongrowingBInverse x0 8 l0 h0 l1 h1"],["9","NongrowingBInverse x1 9 l1 h1 l2 h2"],
 ["17","NongrowingBInverse x2 17 l2 h2 l3 h3"],
 ["tailFirst","NongrowingBInverse x3 (6 + 9 * c4) l3 h3 l4 h4"],
 ["tailLast","NongrowingBInverse x4 (2 + 9 * c5) l4 h4 l5 h5"]
]);
contains("scalar.proof",scalar.body,[
 ["derived_A4_bit","have c4b : c4 ≤ 1 := by omega"],["derived_A5_bit","have c5b : c5 ≤ 1 := by omega"],
 ["first_complement","have firstComplement : l1 + l3 = 1 := by omega"],
 ["second_complement","have secondComplement : l2 + l4 = 1 := by omega"],
 ["first_reflected","have reflected4 : h4 = (c4 + l3) % 2 := by omega"],
 ["last_reflected","have reflected5 : h5 = (c5 + l4) % 2 := by omega"],
 ["both_A9_modes","rcases modes1 with regular | exceptional"],
 ["regular_join","exact Or.inl ⟨by omega, by omega⟩"],
 ["exception_join","exact Or.inr ⟨xNine, outSame, by omega, by omega⟩"],
 ["first_tail_zero","c4 = 0 → x3 + l3 = 3 + 10 * l4 ∧ l5 = l3"],
 ["first_tail_one","c4 = 1 → x3 = 7 + 10 * l4 ∧ l5 + l3 = 1"],
 ["last_tail_zero","c5 = 0 → x4 + l4 = 1 + 10 * l5 ∧ h5 = l4"],
 ["last_tail_one","c5 = 1 → x4 = 5 + 10 * l5 ∧ h5 + l4 = 1"]
]);
check("scalar.no_A9_non9_cast",!scalar.body.includes("cell_equal_outgoing_of_output_ne_nine"));
contains("actual.windows",actual.body,[
 ["whole_first","refine ⟨profile, early, late, ?_⟩"],
 ["first","have first := early.2.2.2.1"],["middle","have middle := early.2.2.2.2.1"],["third","have third := early.2.2.2.2.2"],
 ["fourth","have fourth := late.2.2.2.2.1"],["last","have last := late.2.2.2.2.2"],
 ["prev_index","s - 2 - 1 = s - 3"],["next_index","s - 2 + 1 = s - 1"],["two_index","s - 2 + 2 = s"],
 ["first_rewrite","rw [earlierPrevious, profile.1] at first"],
 ["middle_rewrite","rw [earlierNext, profile.2.1] at middle"],
 ["third_rewrite","rw [earlierNext, earlierTwo, profile.2.2.1] at third"],
 ["fourth_rewrite","rw [profile.2.2.2.1] at fourth"],
 ["last_rewrite","rw [profile.2.2.2.2.1] at last"],
 ["joint_application","first middle third fourth last"]
]);
for(const key of Object.keys(V.scalar_to_actual.actual_substitution))check("actual.bound_argument."+key,actual.body.includes("("+V.scalar_to_actual.actual_substitution[key]+")"));
same("local.complete_type",norm(local.type),"HighEighteenSharedBAt L W P a r u v q h p g b s");
contains("local.binding",local.body,[
 ["whole_parent_first","refine ⟨incoming, ?_⟩"],
 ["four_plus_kappa_guard","intro regularNine uOutZero vOutOne nextVFourteen rOutOne"],
 ["actual_parent_application","incoming.2.2.2.2.2 regularNine uOutZero vOutOne nextVFourteen"],
 ["actual_A_profile","have profile := selected.2 rOutOne"],
 ["intrinsic_room","have earlierPositive := incoming.2.2.1.1"],
 ["derived_three","have three : 3 ≤ s := by omega"],
 ["same_windows","incoming.2.2.2.1 incoming.2.2.2.2.1"]
]);
check("local.room_before_consumer",local.body.indexOf("have three")<local.body.indexOf("exact actual_shared_b_profile"));
same("local.guarded_predicate",norm(at.body),norm("HighEighteenZeroIncomingAt L W P a r u v q h p g b s ∧ (q (s + 1) = 9 → carry u (s + 1) = 0 → carry v (s + 1) = 1 → v (s + 1) = 14 → carry r (s + 1) = 1 → EighteenJointBData L a b s)"));
contains("wrapper.binding",main.body,[
 ["retained_first","refine ⟨retained, ?_⟩"],
 ["same_existing_record","retained.2 k hk exited before i data"],
 ["same_whole_high","refine ⟨supplied.1, ?_⟩"],
 ["same_count","supplied.2 count positive bounded walk eighteen"],
 ["same_exit","exact ⟨sameExit, actual_shared_b_from_incoming"]
]);
check("wrapper.no_new_transport_or_selection",!/\bwalk\s*\(|high_direct_flat_to_existing_exit|seventeen_cluster_attachment/.test(main.body));
same("supply.original_binders",S.original17.binders,main.binders);same("supply.original_args",S.original17.args,main.args);same("supply.parent",S.original17.parent,parent);
same("supply.original_new_premises",S.guards.new_original17_premises,0);same("supply.new_transport",S.selected_count.new_transport_calls,0);same("supply.new_step_selection",S.selected_count.new_step_selection,0);
same("supply.no_C_expansion",S.consumer.new_C_cell_proof,false);same("supply.C_projection",S.consumer.original_projection,"old.2.1");
same("supply.predicates.count",S.predicates.length,3);for(const p of S.predicates)same("supply.predicate."+p.name,p.full_declaration,own(p.name).declaration);
for(const [id,body,name]of [["parent",S.incoming_parent,"HighEighteenZeroIncomingAt"],["window",S.full_window_owner,"ActualBInverseWindow"],["inverse",S.full_inverse_owner,"NongrowingBInverse"],["A",S.full_A_profile,"EighteenHighAProfileAt"],["C",S.consumer.retained_C_supplier,"EightSevenSecondIncoming"]])same("supply.owner."+id,body,used(name).declaration);
const PA=JSON.parse(I.PARENT_API),SC=JSON.parse(I.PARENT_SCOPE),PD=JSON.parse(I.PARENT_DECISION);
same("parent.source",PA.selected.source,A.direct_imports[0].source);same("parent.scope.identity",H.ident(I.PARENT_SCOPE),A.direct_imports[0].scope_correction);
same("parent.scope.supply",S.parent_scope_correction,H.ident(I.PARENT_SCOPE));same("parent.scope.before",SC.scope_edit.before,PD.remaining[3]);
const SE=JSON.parse(I.PARENT_SCOPE_EVIDENCE),evidence=required("PARENT_SCOPE_EVIDENCE.literal_evidence.first_exit_declaration",SE.literal_evidence.first_exit_declaration),eo=required("PARENT_SCOPE_EVIDENCE.defining_source.body",sourceBySHA.get(SE.literal_evidence.defining_source.git_blob));
same("parent.scope.evidence.addendum",SE.preserved_wording_addendum,H.ident(I.PARENT_SCOPE));
same("parent.scope.evidence.wording",SE.wording_unchanged,SC.scope_edit);
same("parent.scope.evidence.owner",H.ident(eo),SE.literal_evidence.defining_source);
const ed=E.apiDecl(eo,"EightFirstExitData",SE.literal_evidence.defining_source.git_blob);ed.body=clean(ed.body);ed.declaration=clean(ed.declaration);
for(const key of ["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration"])same("parent.scope.evidence."+key,ed[key],evidence[key]);
same("parent.scope.inverse",SC.scope_edit.inverse,{replace:SC.scope_edit.after,with:SC.scope_edit.before});
check("parent.scope.no_return_claim",SC.scope_edit.after.includes("does not itself provide FirstGReturn/PostReturn"));


function polynomial(x){
 if(typeof x==="number")return {constant:x};if(typeof x==="string")return {[x]:1};
 const [op,...args]=x;
 if(op==="mul"){const[factor,child]=args;if(typeof factor!=="number")throw Error("nonlinear");return Object.fromEntries(Object.entries(polynomial(child)).map(([k,v])=>[k,factor*v]));}
 if(op!=="add"&&op!=="sub")throw Error("operation");const out={};args.forEach((child,index)=>{const sign=op==="sub"&&index>0?-1:1;for(const[k,v]of Object.entries(polynomial(child)))out[k]=(out[k]||0)+sign*v;});return out;
}
const normalize=p=>Object.fromEntries(Object.entries(p).filter(([k,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));
same("symbolic.relation_count",C.relations.length,10);
for(const row of C.relations)same("symbolic."+row.name,normalize(polynomial(row.left)),normalize(polynomial(row.right)));
same("symbolic.A9_exception_retained",C.scope.regular_and_exceptional_A9_retained,true);same("symbolic.kappa0",C.scope.kappa0_preserved,true);
same("symbolic.no_enumeration",C.scope.enumeration,0);same("symbolic.no_native",C.scope.source_native_verified,false);
same("argument.topics",G.topics.length,30);
for(const obj of [A,S])for(const[k,v]of Object.entries(obj.execution))same("execution."+obj.schema+"."+k,v,0);
return {schema:"P196.R441.AUTHOR_SOURCE_DATA_REPORT.v1",source:A.selected.source,public_inventory:[4,46,3],full_inventory:[508,5262,294],total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),checks,mathematical_topics:G.topics.length,status:checks.every(c=>c.pass)?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"CHECK_FINDING",execution:A.execution};
};