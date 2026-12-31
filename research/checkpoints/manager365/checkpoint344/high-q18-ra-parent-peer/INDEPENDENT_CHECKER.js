return function(I,M,X){
"use strict";
const Z=JSON.parse(I.HELPERS),H=Function(Z.H)(),E=Function(Z.E+";return {apiDecl,binderArgs};")(),R=Function(Z.R+";return {maskLeanPreservingLength,topBoundary};")(),P=Function(I.PARSER)();
const A=JSON.parse(I.API),V=JSON.parse(I.INVERSE),S=JSON.parse(I.SUPPLY),C=JSON.parse(X.AUTHOR_COMPLETE),receipt=JSON.parse(X.AUTHOR_RECEIPT),report=JSON.parse(X.AUTHOR_REPORT),checks=[];
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const mask=s=>R.maskLeanPreservingLength(s),norm=s=>mask(s).replace(/\s+/g," ").trim(),clean=s=>s.slice(0,mask(s).trimEnd().length).trimEnd();
function check(id,ok,detail){checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});}
function same(id,a,b){const ok=eq(a,b);check(id,ok,ok?undefined:{actual:a,expected:b});}
const byPin=new Map(M.inputs.map(x=>[x.identity.git_blob,I[x.role]]));
for(const row of M.inputs){same("input.identity."+row.role,H.ident(I[row.role]),row.identity);}
for(const m of C.members){same("author.member."+m.path,H.ident(m.body),m.identity);}
same("author.complete.identity",H.ident(X.AUTHOR_COMPLETE),X.expected_complete);
same("author.receipt.complete",receipt.complete,X.expected_complete);
same("author.members.count",C.members.length,19);
same("author.inputs.count",M.inputs.length,43);
same("author.selected.source",A.selected.source,H.ident(I.SOURCE));
same("source.pin",H.ident(I.SOURCE).git_blob,"40d638cd6b687b7dca3bf314f6596957efcd5795");
same("source.unchanged.from.partial",H.ident(I.SOURCE),JSON.parse(X.PARTIAL).source);
same("partial.identity",H.ident(X.PARTIAL),X.expected_partial);
const actualNames=[...I.SOURCE.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z_][A-Za-z0-9_']*)/gm)].map(m=>m[1]);
same("own.declaration.names",actualNames,A.declarations.map(d=>d.name));
same("own.declaration.count",actualNames.length,15);
for(const d of [...A.declarations,...A.used_contracts]){
 const src=byPin.get(d.owner);check("contract.owner."+d.qualified,typeof src==="string");if(typeof src!=="string")continue;
 const actual=E.apiDecl(src,d.name,d.owner);actual.body=clean(actual.body);actual.declaration=clean(actual.declaration);
 for(const field of ["qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset"]){same("contract."+d.qualified+"."+field,actual[field],d[field]);}
}
same("used.contract.count",A.used_contracts.length,96);
same("used.owner.count",new Set(A.used_contracts.map(d=>d.owner)).size,29);
const own=A.declarations.filter(d=>!d.header.startsWith("private ")),pub=P.blocks(I.PUBLIC),full=P.blocks(I.FULL),fm=new Map(full.map(b=>[b.query,b]));
const forms=Object.create(null);
for(const b of full){const tag=/^exact Iff\.rfl/.test(b.proof)?"iff":/^exact rfl/.test(b.proof)?"rfl":/^funext\b/.test(b.proof)?"recursive":/^constructor\b/.test(b.proof)?"constructor":"theorem";forms[tag]=(forms[tag]||0)+1;}
const inventory=bs=>[bs.length,bs.reduce((v,b)=>v+b.args.length,0),bs.filter(b=>/^(exact Iff\.rfl|exact rfl|funext\b|constructor\b)/.test(b.proof)).length];
same("public.inventory",inventory(pub),[3,40,2]);same("full.inventory",inventory(full),[489,5047,280]);
same("full.body.forms",forms,{theorem:209,iff:254,recursive:5,rfl:20,constructor:1});
same("full.terminal_rfl_subset",forms.iff+forms.rfl,274);same("full.complete_bodies",forms.iff+forms.rfl+forms.recursive+forms.constructor,280);
same("full.unique_queries",fm.size,full.length);
for(const role of ["PARENT_FULL","Q18_FULL","AR_FULL"]){
 const bs=P.blocks(I[role]);let unchanged=0;
 for(let i=0;i<bs.length;i++){const b=bs[i],f=fm.get(b.query);same("inherited."+role+"."+i+".query",f?.query,b.query);same("inherited."+role+"."+i+".whole_assertion",f?.block,b.block);if(f?.block===b.block)unchanged++;}
 same("inherited.complete."+role,unchanged,bs.length);
}
const parentBlocks=P.blocks(I.PARENT_FULL);
for(let i=0;i<parentBlocks.length;i++)same("parent.order."+i,full[i].query,parentBlocks[i].query);
const usedPublic=[...own,...A.used_contracts];
for(const d of usedPublic){
 const b=fm.get(d.qualified);check("audit.present."+d.qualified,!!b);if(!b)continue;
 same("audit.args."+d.qualified,b.args,d.args);
 same("audit.binders."+d.qualified,norm(b.binders),norm(d.binders));
 const expected=d.kind==="theorem"?d.type:d.qualified+" "+d.args.join(" ")+(d.type==="Prop"?" ↔ ":" = ")+"("+d.body+")";
 same("audit.complete_type."+d.qualified,norm(b.type),norm(expected));
 const proof=norm(b.proof);
 if(d.kind==="theorem")same("audit.application."+d.qualified,proof.replace(/^exact @?/,""),d.qualified+" "+d.args.join(" "));
 else same("audit.reflexive_body."+d.qualified,proof,d.type==="Prop"?"exact Iff.rfl":"exact rfl");
 check("audit.owner_scope."+d.qualified,b.opens.includes(d.namespace));
 if(d.owner===A.selected.source.git_blob){same("audit.public_full."+d.name,pub.find(x=>x.query===d.qualified)?.block,b.block);}
}
same("public.query_set",pub.map(b=>b.query),own.map(d=>d.qualified));
const moduleName="P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut",ns=moduleName.slice(5);
for(const role of ["PUBLIC","FULL"]){
 const first=P.blocks(I[role]).find(b=>b.query.startsWith(ns+"."))?.offset;
 check("audit.own_open_before_first_own_use."+role,Number.isInteger(first)&&I[role].indexOf("open "+ns+"\n")>=0&&I[role].indexOf("open "+ns+"\n")<first);
 check("audit.direct_import."+role,I[role].startsWith("import "+moduleName+"\n"));
}
const sourceImports=[...I.SOURCE.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
same("source.direct_imports",sourceImports,["P196.Direct196Nongrowth.TwoEntryResolvedHClusterAttachment","P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit","P196.Direct196Nongrowth.TwoEntryTenNineAIncomingGate"]);
for(const [role,module] of [["RAW17_CLUSTER",sourceImports[0]],["Q18_OWNER",sourceImports[1]],["ANCESTRAL_AR",sourceImports[2]]]){
 same("import.owner.namespace."+role,I[role].match(/^namespace ([^\n]+)$/m)?.[1],"Direct196Nongrowth."+module.split(".").at(-1));
 same("import.owner.identity."+role,H.ident(I[role]),A.direct_imports.find(x=>x.role===role)?.identity);
}
same("source.public_axiom_requests",[...I.SOURCE.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),own.map(d=>d.name));
same("source.options",[...I.SOURCE.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]);
check("source.no_proof_holes",!/\b(?:sorry|admit|unsafe|axiom|by_contra|native_decide)\b/.test(mask(I.SOURCE).replace(/^#print axioms.*$/gm,"")));
check("audit.no_wrong_carry_owner",!/\bFoldedDecimal\.carry\b/.test(mask(I.PUBLIC+"\n"+I.FULL)));
const carry=A.primitive_carry;
same("carry.defining_owner",carry.source.git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
same("carry.declared_namespace",carry.declared_namespace,"DecimalDigits");
same("carry.complete_body",I.FOUNDATION.slice(carry.offset_utf16,carry.end_utf16),carry.body);
same("carry.body_identity",H.ident(carry.body),carry.identity);
const main=E.apiDecl(I.SOURCE,"seventeen_high_eighteen_ancestor_cut",A.selected.source.git_blob),parent=E.apiDecl(I.RAW17_CLUSTER,"seventeen_cluster_attachment",H.ident(I.RAW17_CLUSTER).git_blob);
same("parent.original17.binders",main.binders,parent.binders);
same("parent.original17.arguments",main.args,["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"]);
same("parent.original17.arity",main.arity,17);
same("parent.complete_conclusion_first",norm(main.type),"("+norm(parent.type)+") ∧ SeventeenHighEighteenAncestryData L W P a r u v q h p g");
same("parent.API_exact",A.original17_parent,parent);
same("parent.supply_exact",S.original17.parent,parent);
same("parent.single_call",(main.body.match(/\bseventeen_cluster_attachment\b/g)||[]).length,1);
same("Q18.single_supplier_call",(main.body.match(/\bhigh_eighteen_departure_to_existing_exit\b/g)||[]).length,1);
for(const token of ["have system := old.1.1.1","have savedSystem := system","upgraded.2 count positive bounded walk eighteen","intro k hk exited before i data","intro count positive bounded walk eighteen"])check("main.retained."+token,main.body.includes(token));
check("main.center_precedes_supplier",main.body.indexOf("have center :=")<main.body.indexOf("have upgraded :="));
check("main.room_precedes_windows",main.body.indexOf("have ancestorRoom")<main.body.indexOf("actual_eighteen_ancestral_cut"));
function outerStrip(t){
 t=norm(t);for(;;){if(t[0]!=="("||t.at(-1)!==")")return t;let depth=0,whole=true;for(let i=0;i<t.length;i++){if(t[i]==="(")depth++;if(t[i]===")")depth--;if(depth===0&&i<t.length-1){whole=false;break;}}if(!whole)return t;t=t.slice(1,-1).trim();}
}
function firstConj(t){t=outerStrip(t);let d=0;for(let i=0;i<t.length;i++){if("([{".includes(t[i]))d++;if(")]}".includes(t[i]))d--;if(t[i]==="∧"&&d===0)return t.slice(0,i).trim();}return t;}
const old=E.apiDecl(I.OLDER_BASE,"EightSeventeenOlderData",H.ident(I.OLDER_BASE).git_blob),mid=E.apiDecl(I.OLDER_SEVENTEEN,"EightSeventeenCarryData",H.ident(I.OLDER_SEVENTEEN).git_blob),sys=E.apiDecl(I.EIGHT_SYSTEM,"EightEntrySystem",H.ident(I.EIGHT_SYSTEM).git_blob);
same("supply.old_first_pair",firstConj(firstConj(old.body)),"EightSeventeenCarryData L W P a r u v q h p g b");
same("supply.mid_first_system",firstConj(mid.body),"EightEntrySystem L W P a r u v q h p g");
same("supply.current_system_owner",sys.owner,"32e190756b755826b57422246af4c528bd66edca");
for(const [field,d] of [["outer",old],["intermediate",mid],["system",sys]])same("supply.complete_projection."+field,S.system_projection[field],clean(d.declaration));
const defs=n=>A.declarations.find(x=>x.name===n),ancestry=defs("HighEighteenAncestralCutAt"),allData=defs("SeventeenHighEighteenAncestryData"),local=defs("actual_eighteen_ancestral_cut"),joint=defs("regular_nine_joint_r_cells"),impossible=defs("no_growing_eighteen_three_eighteen");
for(const d of [ancestry,allData]){const p=S.predicates.find(x=>x.name===d.name);same("supply.full_new_body."+d.name,p.whole_body,d.body);same("supply.full_new_binders."+d.name,p.binders,d.binders);}
const guards=["q (s + 1) = 9 →","carry u (s + 1) = 0 →","carry v (s + 1) = 1 →","v (s + 1) = 14 →","carry r s = 1 →"];
for(const [i,g] of guards.entries())check("result.guard."+i,ancestry.body.includes(g));
check("result.whole_Q18_first",ancestry.body.startsWith("HighEighteenDepartureExitData W P q h p g u v s ∧"));
for(const x of ["ActualAGrowingWindow L W a r (s - 1)","ActualAGrowingWindow L W a r s"])check("result.complete_window."+x,ancestry.body.includes(x));
const outputs=["carry r (s + 1) = 1","r (s - 1) = 17","r s = 13","r (s + 1) = 18","carry r (s - 1) = 1","carry r (W - (s - 1)) = 1","carry r (W - s) = 1","carry r (W - (s + 1)) = 1","carry r (s + 2) = 1","carry r (W - (s + 2)) = 0"];
for(const [i,o]of outputs.entries())check("result.correlated_port."+i,ancestry.body.includes(o));
same("local.actual_A_window_calls",(local.body.match(/\bactual_a_window L W a r\b/g)||[]).length,2);
same("local.actual_R_map_calls",(local.body.match(/\bactual_ng_cell W r\b/g)||[]).length,3);
check("local.saved_Q18",local.body.includes("refine ⟨saved, previousA, currentA, ?_⟩"));
for(const x of ["have previousU : u (s - 1) = 16","have uCurrent : u s = 8","have nextU : u (s + 1) = 17","have uPreviousBack : carry u (W - s) = 0","have vPreviousBack : carry v (W - s) = 1"])check("local.physical_reduction."+x,local.body.includes(x));
check("local.true_following_cell",local.body.includes("have followingU := data.2.2.2.1.2.2.1.1"));
check("local.current_shared_reflection",local.body.includes("have outer : carry r (W - s) = carry r (s + 1) := sameCurrent.symm"));
check("local.shared_rewrite",local.body.includes("rw [outer] at previousR currentR"));
check("local.only_zero_cut_test",local.body.includes("by_cases zero : carry r (s + 1) = 0"));
for(const cell of ["Cell rp 16 d previousBack 1 k","Cell rs 8 1 k k inner","Cell rn 17 k inner nextOut nextInner"])check("joint.full_cell."+cell,joint.binders.includes(cell));
check("joint.shared_outlet_family",joint.type.includes("rp + k = 18 ∧ rs = 3 + 10 * k ∧ rn = 18"));
for(const w of ["GrowingAWindow w x y c0 c1 b0 c2 b1 b2 c3 b3 18 3","GrowingAWindow x y z c1 c2 b1 c3 b2 b3 c4 b4 3 18"])check("overlap.full_window."+w,impossible.binders.includes(w));
for(const x of ["have currentRemainder : y + b3 = 10 * b2 + 9","have followingRemainder : z + c3 = 10 * c4 + 9","have currentNine : y = 9 ∧ b2 = 0 ∧ b3 = 0","have c2One : c2 = 1","have b1One : b1 = 1","have xThirteen : x = 13","have earlierBound : w + c1 ≤ 10 * b0 + 9"])check("overlap.exact_obligation."+x,impossible.body.includes(x));
check("overlap.actual_same_coefficients",norm(local.body).includes(norm("(a (s - 2)) (a (s - 1)) (a s) (a (s + 1))")));
check("overlap.actual_same_carries",norm(local.body).includes(norm("(carry a (s - 2)) (carry a (s - 1)) (carry a s) (carry a (s + 1)) (carry a (s + 2))")));
check("overlap.actual_same_reflections",norm(local.body).includes(norm("(carry a (L - (s - 2))) (carry a (L - (s - 1))) (carry a (L - s)) (carry a (L - (s + 1))) (carry a (L - (s + 2)))")));
same("copy.count",A.copied_private.length,9);
for(const d of A.copied_private){
 const body=byPin.get(d.owner.git_blob);
 same("copy.owner_slice."+d.name,body.slice(d.owner_offset_utf16,d.owner_offset_utf16+d.declaration.length),d.declaration);
 same("copy.target_slice."+d.name,I.SOURCE.slice(d.selected_offset_utf16,d.selected_offset_utf16+d.declaration.length),d.declaration);
 same("copy.literal_identity."+d.name,H.ident(d.declaration),d.identity);
 same("copy.inverse_record."+d.name,V.copied_private.find(x=>x.name===d.name),d);
}
same("inverse.empty_preimage",V.source.preimage.content,"");
same("inverse.exact_postimage",V.source.postimage.content,I.SOURCE);
same("inverse.postimage_identity",H.ident(V.source.postimage.content),V.source.postimage.identity);
same("inverse.full_forward",V.audit.inverse.prefix+I.PARENT_FULL+V.audit.inverse.suffix,I.FULL);
same("inverse.full_reverse",I.FULL.slice(V.audit.inverse.prefix.length,I.FULL.length-V.audit.inverse.suffix.length),I.PARENT_FULL);
const generated=Function(I.GENERATOR)()(I);same("generator.public_exact",generated.PUBLIC,I.PUBLIC);same("generator.full_exact",generated.FULL,I.FULL);
const original=JSON.parse(X.AUTHOR_FIRST_REPORT),correction=JSON.parse(X.AUTHOR_OBSERVER_CORRECTION);
same("history.first.total",original.total,3749);same("history.first.passed",original.passed,3748);
same("history.first.failure_id",original.failed.map(c=>c.id),["audit.application.Direct196Nongrowth.TwoEntryUniformNineBandCore.nine_state_not_at_center"]);
const sp=correction.exact_span;
same("history.checker_original_span",X.AUTHOR_FIRST_CHECKER.slice(sp.offset_utf16,sp.offset_utf16+sp.before.length),sp.before);
same("history.checker_one_span_forward",X.AUTHOR_FIRST_CHECKER.slice(0,sp.offset_utf16)+sp.after+X.AUTHOR_FIRST_CHECKER.slice(sp.offset_utf16+sp.before.length),X.AUTHOR_CHECKER);
same("history.checker_one_span_reverse",X.AUTHOR_CHECKER.slice(0,sp.offset_utf16)+sp.before+X.AUTHOR_CHECKER.slice(sp.offset_utf16+sp.after.length),X.AUTHOR_FIRST_CHECKER);
same("author.report.total",report.total,3749);same("author.report.passed",report.passed,3749);same("author.report.failed",report.failed,[]);
same("author.reproduction.byte_exact",X.AUTHOR_REPRODUCTION,X.AUTHOR_REPORT);
same("author.reproduction.identity",H.ident(X.AUTHOR_REPRODUCTION),H.ident(X.AUTHOR_REPORT));
same("source.candidate_after_author_observer",H.ident(I.SOURCE).git_blob,"40d638cd6b687b7dca3bf314f6596957efcd5795");
for(const[k,v]of Object.entries(A.execution))same("execution."+k,v,0);
same("check_ids.unique",new Set(checks.map(c=>c.id)).size,checks.length);
return{schema:"P196.Agent295.HighEighteenRA.INDEPENDENT_CHECKS.v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED":"CHECK_FINDING",source:H.ident(I.SOURCE),public_inventory:[3,40,2],full_inventory:[489,5047,280],full_body_forms:forms,total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),checks,execution:{native:0,host:0,provider:0,ref:0,branch:0,enumeration:0}};
};
