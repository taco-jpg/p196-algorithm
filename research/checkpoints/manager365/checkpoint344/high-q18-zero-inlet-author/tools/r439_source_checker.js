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

const own=n=>A.declarations.find(d=>d.name===n),used=n=>A.used_contracts.find(d=>d.name===n);
const main=own("seventeen_high_eighteen_zero_inlet"),parent=A.original17_parent;
const publicDecls=A.declarations.filter(d=>!d.header.startsWith("private "));
const pub=P.blocks(I.PUBLIC),full=P.blocks(I.FULL),prior=P.blocks(I.PARENT_FULL);
const inv=bs=>[bs.length,bs.reduce((n,b)=>n+b.args.length,0),bs.filter(b=>/^(?:exact Iff\.rfl|exact rfl|funext\b|constructor\b)/.test(b.proof)).length];
same("inventory.public",inv(pub),[3,40,2]);same("inventory.full",inv(full),[492,5087,282]);same("inventory.parent",inv(prior),[489,5047,280]);
same("inventory.public.metadata",A.counts.public,inv(pub));same("inventory.full.metadata",A.counts.full,inv(full));
same("api.used.count",A.used_contracts.length,99);same("api.own.count",A.declarations.length,5);
same("full.query.uniqueness",new Set(full.map(b=>b.query)).size,492);
for(let i=0;i<prior.length;i++){same("parent.query."+i,full[i].query,prior[i].query);same("parent.block."+i,full[i].block,prior[i].block);}
for(let i=0;i<pub.length;i++){const d=publicDecls[i],b=pub[i],tail=full[prior.length+i];
 same("public.query."+d.name,b.query,d.qualified);same("public.binders."+d.name,norm(b.binders),norm(d.binders));
 same("public.args."+d.name,b.args,d.args);same("full.new."+d.name,tail.block,b.block);
 if(d.kind==="theorem"){same("public.type."+d.name,norm(b.type),norm(d.type));same("public.application."+d.name,clean(b.proof),"exact "+d.qualified+" "+d.args.join(" "));}
 else{same("public.body."+d.name,norm(b.type),norm(d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")"));same("public.rfl."+d.name,clean(b.proof),"exact Iff.rfl");}
 check("public.namespace."+d.name,I.PUBLIC.includes("open "+d.namespace+"\n"));check("full.namespace."+d.name,I.FULL.includes("open "+d.namespace+"\n"));
}

const generated=Function(I.GENERATOR)()({SOURCE:I.SOURCE,HELPERS:I.HELPERS,PARENT_FULL:I.PARENT_FULL});
same("generator.public",generated.PUBLIC,I.PUBLIC);same("generator.full",generated.FULL,I.FULL);
same("inverse.source.forward",V.source.forward.text,I.SOURCE);same("inverse.source.reverse",V.source.reverse.text,I.SOURCE);
same("inverse.source.empty",V.source.preimage,H.ident(""));same("inverse.source.selected",V.source.postimage,H.ident(I.SOURCE));
same("inverse.audit.forward",V.audit.prefix+I.PARENT_FULL+V.audit.suffix,I.FULL);
same("inverse.audit.reverse",I.FULL.slice(V.audit.prefix.length,I.FULL.length-V.audit.suffix.length),I.PARENT_FULL);
same("inverse.audit.public",V.audit.public_body,I.PUBLIC);same("inverse.audit.generator",V.audit.generator,H.ident(I.GENERATOR));
same("inverse.audit.prefix",V.audit.prefix,generated.inverse.prefix);same("inverse.audit.suffix",V.audit.suffix,generated.inverse.suffix);
same("original17.binders",main.binders,parent.binders);same("original17.args",main.args,parent.args);same("original17.arity",main.arity,17);
check("original17.parent_first",main.type.trim().startsWith("("+parent.type.trim()+") ∧"));
same("original17.parent.complete",parent,used("seventeen_high_eighteen_ancestor_cut"));
same("original17.parent.source",parent.owner,"40d638cd6b687b7dca3bf314f6596957efcd5795");
same("original17.parent.calls",(main.body.match(/seventeen_high_eighteen_ancestor_cut\b/g)||[]).length,1);
check("original17.no_separate_cluster_call",!main.body.includes("seventeen_cluster_attachment"));
same("source.imports",[...I.SOURCE.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut"]);
same("source.options",[...I.SOURCE.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]);
check("source.no_unproved_primitives",!/\b(sorry|admit|native_decide|by_contra)\b|\bNat\.find\b|^axiom\b/m.test(R.maskLeanPreservingLength(I.SOURCE)));
check("source.no_numeric_loop",!/\b(decide|interval_cases|fin_cases)\b/.test(R.maskLeanPreservingLength(I.SOURCE)));

const supplied=own("SeventeenHighEighteenZeroInletData"),at=own("HighEighteenAncestralZeroInletAt"),actual=own("actual_regular_nine_r_inlet_zero"),bound=own("growing_thirteen_eighteen_preceding_bound");
same("predicate.four_guard_body",norm(at.body),norm("HighEighteenAncestralCutAt L W P a r u v q h p g s ∧ (q (s + 1) = 9 → carry u (s + 1) = 0 → carry v (s + 1) = 1 → v (s + 1) = 14 → carry r s = 0)"));
for(const [id,s]of [
 ["high_first","HighDirectFlatExitData W P q h p g u v i (3 + k) ∧"],
 ["same_count","HighDirectFlatWalk W P q h p g u v i (3 + k) count"],
 ["same_exit","3 + k = i + 2 * count + 1"]
])check("predicate."+id,supplied.body.includes(s));
for(const [id,s]of [
 ["same_system","have system := old.1.1.1"],
 ["same_R_bound","DecimalDigits.carry_bounded r W ar.2.2.1"],
 ["same_supplied","retained.2 k hk exited before i data"],
 ["same_count","supplied.2 count positive bounded walk eighteen"],
 ["room_from_cut","have ancestorRoom := cut.2.2.1.2.1"],
 ["same_exit","exact ⟨sameExit, actual_regular_nine_r_inlet_zero"]
])check("wrapper."+id,main.body.includes(s));
check("wrapper.room_before_bit",main.body.indexOf("have ancestorRoom")<main.body.indexOf("have rInBit"));
for(const [id,s]of [
 ["cut_first","refine ⟨cut, ?_⟩"],["guards","intro regularNine uOutZero vOutOne nextVFourteen"],
 ["actual_inlet_split","by_cases zero : carry r s = 0"],["hypothetical_one","have one : carry r s = 1 := by omega"],
 ["parent_guard_call","cut.2.2.2 regularNine uOutZero vOutOne nextVFourteen one"],
 ["previous_window","have previousA := cut.2.1"],["current_window","have currentA := cut.2.2.1"],
 ["intrinsic_room","have previousPositive := previousA.1"],
 ["previous_rewrite","rw [previousPrevious, adjacent, previousFollowing, rp, rs] at previousWindow"],
 ["current_rewrite","rw [rs, rn] at currentWindow"],
 ["consumes17","(carry a (L - (s + 2))) 17 previousWindow currentWindow"]
])check("actual."+id,actual.body.includes(s));
check("actual.room_before_rewrite",actual.body.indexOf("have two : 2 ≤ s")<actual.body.indexOf("rw [previousPrevious"));
for(const x of ["s - 1 - 1 = s - 2","s - 1 + 1 = s","s - 1 + 2 = s + 1"])check("actual.index."+x,actual.body.includes(x));

same("bound.result",norm(bound.type),"rp ≤ 15");
for(const [id,s]of [
 ["previous","GrowingAWindow w x y c0 c1 b0 c2 b1 b2 c3 b3 rp 13"],
 ["current","GrowingAWindow x y z c1 c2 b1 c3 b2 b3 c4 b4 13 18"]
])check("bound."+id,bound.binders.includes(s));
for(const [id,s]of [
 ["last_remainder","have currentRemainder : y + b3 = 10 * b2 + 9"],
 ["shared_head","have sharedHeadBound : x + b1 ≤ 10 * c2 + 5"],
 ["earlier_reflection","_earlierLow, earlierBack"],
 ["earlier_bound","have earlierRemainderBound : w + c1 ≤ 10 * b0 + 10"],
 ["eight","y = 8 ∧ b2 = 0 ∧ b3 = 1"],
 ["nine","y = 9 ∧ b2 = 0 ∧ b3 = 0"],
 ["eighteen","y = 18 ∧ b2 = 1 ∧ b3 = 1"]
])check("bound."+id,bound.body.includes(s));
same("supply.original17.binders",S.original17.binders,main.binders);same("supply.original17.args",S.original17.args,main.args);
same("supply.original17.parent",S.original17.parent,parent);
same("supply.system",S.true_bit.system,used("EightEntrySystem").declaration);
same("supply.carry_bound",S.true_bit.supplier,used("carry_bounded").declaration);
same("supply.scalar_window",S.window_join.scalar_window,used("GrowingAWindow").declaration);
same("supply.actual_window",S.window_join.actual_window,used("ActualAGrowingWindow").declaration);
same("supply.retained_cut",S.window_join.retained_cut,used("HighEighteenAncestralCutAt").declaration);
same("supply.predicate.count",S.predicates.length,2);
for(const row of S.predicates)same("supply.predicate."+row.name,row.full_declaration,own(row.name).declaration);
same("supply.no_new_transport",S.same_count.new_high_transport_calls,0);
same("supply.no_new_bit_premise",S.true_bit.new_caller_premise,false);
same("source.old_API_source",JSON.parse(I.PARENT_API).selected.source,A.direct_imports[0].source);
function polynomial(x){
 if(typeof x==="number")return {constant:x};if(typeof x==="string")return {[x]:1};
 const [op,...args]=x;
 if(op==="mul"){const[factor,child]=args;if(typeof factor!=="number")throw Error("nonlinear");return Object.fromEntries(Object.entries(polynomial(child)).map(([k,v])=>[k,factor*v]));}
 if(op!=="add"&&op!=="sub")throw Error("operation");const out={};args.forEach((child,index)=>{const sign=op==="sub"&&index>0?-1:1;for(const[k,v]of Object.entries(polynomial(child)))out[k]=(out[k]||0)+sign*v;});return out;
}
const normalize=p=>Object.fromEntries(Object.entries(p).filter(([k,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));
for(const row of C.relations)same("symbolic."+row.name,normalize(polynomial(row.left)),normalize(polynomial(row.right)));
same("symbolic.offset_sum",C.bound.head_offset+C.bound.earlier_offset,C.bound.output_bound);
same("symbolic.gap",C.bound.retained_preceding_output-C.bound.output_bound,C.bound.strict_gap);
check("symbolic.positive_gap",C.bound.strict_gap>0);same("symbolic.actual_binding",C.actual_binding,S.window_join);
same("argument.topics",G.topics.length,26);
for(const[k,v]of Object.entries(A.execution))same("execution."+k,v,0);
return {schema:"P196.R439.AUTHOR_SOURCE_DATA_REPORT.v1",source:A.selected.source,public_inventory:[3,40,2],full_inventory:[492,5087,282],total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),checks,mathematical_topics:G.topics.length,status:checks.every(c=>c.pass)?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"CHECK_FINDING",execution:A.execution};
};