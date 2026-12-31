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
const pub=P.blocks(I.PUBLIC),full=P.blocks(I.FULL),parent=P.blocks(I.PARENT_FULL);
const inventory=bs=>[bs.length,bs.reduce((n,b)=>n+b.args.length,0),bs.filter(b=>/^(?:exact Iff\\.rfl|exact rfl|funext\\b|constructor\\b)/.test(b.proof)).length];
same("inventory.public",inventory(pub),[3,40,2]);same("inventory.full",inventory(full),[489,5047,280]);same("inventory.parent",inventory(parent),[412,4056,232]);same("inventory.q18",inventory(P.blocks(I.Q18_FULL)),[387,3613,218]);same("inventory.ar",inventory(P.blocks(I.AR_FULL)),[327,2805,185]);
const fm=new Map(full.map(b=>[b.query,b])),pm=new Map(parent.map(b=>[b.query,b])),um=new Map(pub.map(b=>[b.query,b]));
same("full.queries.unique",fm.size,full.length);
for(const[i,b]of parent.entries()){same("inherited."+i+".query",full[i].query,b.query);same("inherited."+i+".complete_assertion",full[i].block,b.block);}
const accumulated=new Map(pm);
for(const [role,expectedShared,expectedAdded]of [["Q18_FULL",332,55],["AR_FULL",308,19]]){
 let shared=0,added=0;
 for(const b of P.blocks(I[role])){if(accumulated.has(b.query)){shared++;same("merge.common."+role+"."+b.query,accumulated.get(b.query).block,b.block);}else{added++;accumulated.set(b.query,b);same("merge.added."+role+"."+b.query,fm.get(b.query)?.block,b.block);}}
 same("merge.shared."+role,shared,expectedShared);same("merge.added."+role,added,expectedAdded);
}
for(const d of [...A.declarations.filter(d=>!d.header.startsWith("private ")),...A.used_contracts]){
 const b=fm.get(d.qualified);check("audit.exists."+d.qualified,!!b);if(!b)continue;
 same("audit.binders."+d.qualified,norm(b.binders),norm(d.binders));same("audit.ordered_arguments."+d.qualified,b.args,d.args);
 const expected=d.kind==="theorem"?d.type:d.qualified+" "+d.args.join(" ")+(d.type==="Prop"?" ↔ ":" = ")+"("+d.body+")";
 same("audit.full_type_or_body."+d.qualified,norm(b.type),norm(expected));
 if(d.kind==="theorem")same("audit.application."+d.qualified,b.proof.replace(/^exact @?/,""),d.qualified+" "+d.args.join(" "));
 else same("audit.reflexivity."+d.qualified,b.proof,d.type==="Prop"?"exact Iff.rfl":"exact rfl");
 check("audit.namespace."+d.qualified,b.opens.includes(d.namespace),{owner_namespace:d.namespace});
 if(d.owner===A.selected.source.git_blob)same("audit.public_full."+d.name,um.get(d.qualified)?.block,b.block);
}
const generated=Function(I.GENERATOR)()({HELPERS:I.HELPERS,PARSER:I.PARSER,SOURCE:I.SOURCE,PARENT_FULL:I.PARENT_FULL,Q18_FULL:I.Q18_FULL,AR_FULL:I.AR_FULL});
same("generator.public",generated.PUBLIC,I.PUBLIC);same("generator.full",generated.FULL,I.FULL);
same("inverse.source",V.source.postimage.content,I.SOURCE);same("inverse.empty",V.source.preimage.content,"");same("inverse.source_hash",H.ident(V.source.postimage.content),V.source.postimage.identity);
same("inverse.full_forward",V.audit.inverse.prefix+I.PARENT_FULL+V.audit.inverse.suffix,I.FULL);
const recovered=I.FULL.slice(V.audit.inverse.prefix.length,I.FULL.length-V.audit.inverse.suffix.length);
same("inverse.full_reverse",recovered,I.PARENT_FULL);same("inverse.parent_hash",H.ident(recovered),V.audit.parent);same("inverse.merges",V.audit.merges,generated.merges);same("inverse.missing",V.audit.missing,generated.missing);
for(const c of A.copied_private){
 const owner=sourceBySHA.get(c.owner.git_blob);check("copy.owner."+c.name,typeof owner==="string");if(typeof owner!=="string")continue;
 same("copy.old."+c.name,owner.slice(c.owner_offset_utf16,c.owner_offset_utf16+c.declaration.length),c.declaration);
 same("copy.new."+c.name,I.SOURCE.slice(c.selected_offset_utf16,c.selected_offset_utf16+c.declaration.length),c.declaration);
 same("copy.identity."+c.name,H.ident(c.declaration),c.identity);
 same("copy.inverse."+c.name,V.copied_private.find(x=>x.name===c.name),c);
}
same("source.imports",[...I.SOURCE.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryResolvedHClusterAttachment","P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit","P196.Direct196Nongrowth.TwoEntryTenNineAIncomingGate"]);
same("source.options",[...I.SOURCE.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]);
same("source.queries",[...I.SOURCE.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),A.declarations.filter(d=>!d.header.startsWith("private ")).map(d=>d.name));
check("source.no_holes",!/\b(?:sorry|admit|unsafe|axiom|by_contra)\b|Nat\.find/.test(R.maskLeanPreservingLength(I.SOURCE).replace(/^#print axioms.*$/gm,"")));
check("source.no_mathlib",!/^import Mathlib/m.test(I.SOURCE));
const carry=A.primitive_carry;same("carry.namespace",carry.declared_namespace,"DecimalDigits");same("carry.literal",I.FOUNDATION.slice(carry.offset_utf16,carry.end_utf16),carry.body);same("carry.identity",H.ident(carry.body),carry.identity);
for(const d of S.predicates){const x=A.declarations.find(a=>a.name===d.name);same("supply.body."+d.name,d.whole_body,x.body);same("supply.binders."+d.name,d.binders,x.binders);}


const own=n=>A.declarations.find(d=>d.name===n),used=n=>A.used_contracts.find(d=>d.name===n),main=own("seventeen_high_eighteen_ancestor_cut"),local=own("actual_eighteen_ancestral_cut"),joint=own("regular_nine_joint_r_cells"),window=own("no_growing_eighteen_three_eighteen");
same("public.count",pub.length,3);same("main.original17.arity",main.arity,17);same("main.original17.binders",main.binders,A.original17_parent.binders);same("main.original17.args",main.args,A.original17_parent.args);
check("main.whole_parent_first",norm(main.type).startsWith("("+norm(A.original17_parent.type)+") ∧"));
same("main.one_parent_call",(main.body.match(/\\bseventeen_cluster_attachment\\b/g)||[]).length,1);
same("main.one_q18_call",(main.body.match(/\\bhigh_eighteen_departure_to_existing_exit\\b/g)||[]).length,1);
check("main.same_system",main.body.includes("have system := old.1.1.1")&&main.body.includes("have savedSystem := system"));
check("main.center_before_q18",main.body.indexOf("have center := supplied_exit_center_bound")<main.body.indexOf("have upgraded :="));
check("main.same_count",main.body.includes("upgraded.2 count positive bounded walk eighteen"));
check("main.room_before_windows",main.body.indexOf("have ancestorRoom")<main.body.indexOf("actual_eighteen_ancestral_cut"));
check("main.no_new_earlier_history",!main.binders.includes("HighDirectFlatExitData")&&!main.binders.includes("room"));
check("local.whole_q18_first",own("HighEighteenAncestralCutAt").body.startsWith("HighEighteenDepartureExitData W P q h p g u v s ∧"));
for(const guard of ["q (s + 1) = 9 →","carry u (s + 1) = 0 →","carry v (s + 1) = 1 →","v (s + 1) = 14 →","carry r s = 1 →"])check("guard."+guard,own("HighEighteenAncestralCutAt").body.includes(guard));
check("local.window_at_previous",local.body.includes("actual_a_window L W a r (s - 1)"));
check("local.window_at_current",local.body.includes("actual_a_window L W a r s"));
same("local.window_count",(local.body.match(/\\bactual_a_window\\b/g)||[]).length,2);
check("local.windows_retained",local.body.includes("refine ⟨saved, previousA, currentA, ?_⟩"));
check("local.guards_after_retention",local.body.indexOf("intro regularNine uOutZero vOutOne nextVFourteen rInOne")>local.body.indexOf("refine ⟨saved, previousA, currentA, ?_⟩"));
check("local.actual_q18_UV",local.body.includes("have highUV := data.2.2.2.2.1"));
check("local.previous_middle",local.body.includes("rcases data.2.1"));
check("local.previous_middle_reflection",local.body.includes("have uPreviousBack : carry u (W - s) = 0")&&local.body.includes("have vPreviousBack : carry v (W - s) = 1"));
check("local.previous_U16",local.body.includes("have previousU : u (s - 1) = 16"));
check("local.current_U8",local.body.includes("have uCurrent : u s = 8"));
check("local.following_actual_U",local.body.includes("have followingU := data.2.2.2.1.2.2.1.1"));
check("local.following_U17",local.body.includes("have nextU : u (s + 1) = 17"));
check("local.actual_UV_rewrite",local.body.includes("rw [nextVFourteen, uOutZero, uInner, twice] at followingU"));
same("local.three_actual_R_cells",(local.body.match(/\\bactual_ng_cell W r\\b/g)||[]).length,3);
for(const name of ["previousR","currentR","followingR"])check("local.actual_map_"+name,new RegExp("rw \\[mapR[^\\n]* at "+name).test(local.body));
check("local.shared_current_cut",local.body.includes("have outer : carry r (W - s) = carry r (s + 1) := sameCurrent.symm"));
check("local.shared_rewrite",local.body.includes("rw [outer] at previousR currentR"));
check("local.joint_call",local.body.includes("regular_nine_joint_r_cells (r (s - 1)) (r s) (r (s + 1))"));
check("local.zero_only_contradiction",local.body.includes("by_cases zero : carry r (s + 1) = 0"));
check("local.same_current_window",local.body.includes("rw [rs, rn] at currentWindow"));
check("local.same_previous_window",local.body.includes("rw [previousPrevious, adjacent, previousFollowing, rp, rs] at previousWindow"));
check("local.actual_A_arguments",norm(local.body).includes(norm("(a (s - 2)) (a (s - 1)) (a s) (a (s + 1))")));
check("local.actual_reflected_arguments",norm(local.body).includes(norm("(carry a (L - (s - 2))) (carry a (L - (s - 1))) (carry a (L - s)) (carry a (L - (s + 1))) (carry a (L - (s + 2)))")));
check("joint.complete_three_cells",joint.binders.includes("(previous : Cell rp 16 d previousBack 1 k)")&&joint.binders.includes("(current : Cell rs 8 1 k k inner)")&&joint.binders.includes("(following : Cell rn 17 k inner nextOut nextInner)"));
check("joint.correlated_profile",joint.type.includes("rp + k = 18 ∧ rs = 3 + 10 * k ∧ rn = 18"));
check("window.literal_overlap",window.binders.includes("GrowingAWindow w x y c0 c1 b0 c2 b1 b2 c3 b3 18 3")&&window.binders.includes("GrowingAWindow x y z c1 c2 b1 c3 b2 b3 c4 b4 3 18"));
check("window.true_remainders",window.body.includes("y + b3 = 10 * b2 + 9")&&window.body.includes("z + c3 = 10 * c4 + 9"));
check("window.shared_boundary",window.body.includes("have xThirteen : x = 13")&&window.body.includes("have c2One : c2 = 1")&&window.body.includes("have b1One : b1 = 1"));
check("window.earlier_true_bound",window.body.includes("have earlierBound : w + c1 ≤ 10 * b0 + 9"));
check("output.surviving_profile",own("HighEighteenAncestralCutAt").body.includes("r (s - 1) = 17 ∧ r s = 13 ∧ r (s + 1) = 18"));
check("output.true_last_reflection",own("HighEighteenAncestralCutAt").body.includes("carry r (W - (s + 2)) = 0"));
check("output.high_data_first",own("SeventeenHighEighteenAncestryData").body.includes("HighDirectFlatExitData W P q h p g u v i (3 + k) ∧"));
same("supply.original17.binders",S.original17.binders,main.binders);same("supply.original17.args",S.original17.args,main.args);same("supply.parent",S.original17.parent,A.original17_parent);
for(const[field,name]of [["outer","EightSeventeenOlderData"],["intermediate","EightSeventeenCarryData"],["system","EightEntrySystem"]])same("supply.projection."+field,S.system_projection[field],used(name).declaration);
same("copy.count",A.copied_private.length,9);same("used.contracts",A.used_contracts.length,96);
function polynomial(x){
 if(typeof x==="number")return {"constant":x};
 if(typeof x==="string")return {[x]:1};
 const [op,...args]=x;if(op==="mul"){const [factor,child]=args;if(typeof factor!=="number")throw Error("nonlinear certificate");return Object.fromEntries(Object.entries(polynomial(child)).map(([k,v])=>[k,factor*v]));}
 if(op!=="add"&&op!=="sub")throw Error("unknown symbolic operation");
 const out={};args.forEach((child,index)=>{const sign=op==="sub"&&index>0?-1:1;for(const[k,v]of Object.entries(polynomial(child)))out[k]=(out[k]||0)+sign*v;});return out;
}
const normalize=p=>Object.fromEntries(Object.entries(p).filter(([k,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));
for(const r of C.relations)same("symbolic."+r.name,normalize(polynomial(r.left)),normalize(polynomial(r.right)));
same("symbolic.strict_gap",C.bound_gap.required_offset-C.bound_gap.upper_offset,C.bound_gap.strict_gap);check("symbolic.positive_gap",C.bound_gap.strict_gap>0);
same("symbolic.actual_binding",C.actual_binding,S.window_join);
same("argument.topics",G.topics.length,34);
for(const[k,v]of Object.entries(A.execution))same("execution."+k,v,0);
return{schema:"P196.R438.AUTHOR_SOURCE_DATA_REPORT.v1",source:A.selected.source,public_inventory:[3,40,2],full_inventory:[489,5047,280],total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),checks,mathematical_topics:G.topics.length,status:checks.every(c=>c.pass)?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"CHECK_FINDING",execution:A.execution};
};