return function(I,M){
"use strict";
const Z=JSON.parse(I.HELPERS),H=Function(Z.H)(),E=Function(Z.E+";return {apiDecl,binderArgs};")(),R=Function(Z.R+";return {maskLeanPreservingLength,topBoundary};")(),P=Function(I.PARSER)();
const A=JSON.parse(I.API),V=JSON.parse(I.INVERSE),S=JSON.parse(I.SUPPLY),G=JSON.parse(I.ARGUMENT),checks=[];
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
const pub=P.blocks(I.PUBLIC),full=P.blocks(I.FULL),parent=P.blocks(I.PARENT_FULL),other=P.blocks(I.VARIABLE_FULL);
const inventory=bs=>[bs.length,bs.reduce((n,b)=>n+b.args.length,0),bs.filter(b=>/^(?:exact Iff\.rfl|exact rfl|funext\b|constructor\b)/.test(b.proof)).length];
same("inventory.public",inventory(pub),[5,83,2]);same("inventory.full",inventory(full),[382,3602,214]);same("inventory.parent",inventory(parent),[373,3451,210]);same("inventory.variable",inventory(other),[324,2817,181]);
const fm=new Map(full.map(b=>[b.query,b])),pm=new Map(parent.map(b=>[b.query,b])),um=new Map(pub.map(b=>[b.query,b]));
same("full.queries.unique",fm.size,full.length);
for(const[i,b]of parent.entries()){same("inherited."+i+".query",full[i].query,b.query);same("inherited."+i+".complete_assertion",full[i].block,b.block);}
let shared=0,added=0;for(const b of other){if(pm.has(b.query)){shared++;same("merge.common."+b.query,pm.get(b.query).block,b.block);}else{added++;same("merge.missing."+b.query,fm.get(b.query)?.block,b.block);}}
same("merge.shared_count",shared,320);same("merge.added_count",added,4);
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
const generated=Function(I.GENERATOR)()({HELPERS:I.HELPERS,PARSER:I.PARSER,SOURCE:I.SOURCE,PARENT_FULL:I.PARENT_FULL,VARIABLE_FULL:I.VARIABLE_FULL});
same("generator.public",generated.PUBLIC,I.PUBLIC);same("generator.full",generated.FULL,I.FULL);
same("inverse.source",V.source.postimage.content,I.SOURCE);same("inverse.empty",V.source.preimage.content,"");same("inverse.source_hash",H.ident(V.source.postimage.content),V.source.postimage.identity);
same("inverse.full_forward",V.audit.inverse.prefix+I.PARENT_FULL+V.audit.inverse.suffix,I.FULL);
const recovered=I.FULL.slice(V.audit.inverse.prefix.length,I.FULL.length-V.audit.inverse.suffix.length);
same("inverse.full_reverse",recovered,I.PARENT_FULL);same("inverse.parent_hash",H.ident(recovered),V.audit.parent);same("inverse.shared",V.audit.common,generated.common);same("inverse.missing",V.audit.missing,generated.missing);
for(const c of A.copied_private){
 const owner=sourceBySHA.get(c.owner.git_blob);check("copy.owner."+c.name,typeof owner==="string");if(typeof owner!=="string")continue;
 same("copy.old."+c.name,owner.slice(c.owner_offset_utf16,c.owner_offset_utf16+c.declaration.length),c.declaration);
 same("copy.new."+c.name,I.SOURCE.slice(c.selected_offset_utf16,c.selected_offset_utf16+c.declaration.length),c.declaration);
 same("copy.identity."+c.name,H.ident(c.declaration),c.identity);
 same("copy.inverse."+c.name,V.copied_private.find(x=>x.name===c.name),c);
}
same("source.imports",[...I.SOURCE.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryDirectFlatHighOneReturn","P196.Direct196Nongrowth.TwoEntryTenOneVariableTransport"]);
same("source.options",[...I.SOURCE.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]);
same("source.queries",[...I.SOURCE.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),A.declarations.filter(d=>!d.header.startsWith("private ")).map(d=>d.name));
check("source.no_holes",!/\b(?:sorry|admit|unsafe|axiom|by_contra)\b|Nat\.find/.test(R.maskLeanPreservingLength(I.SOURCE).replace(/^#print axioms.*$/gm,"")));
check("source.no_mathlib",!/^import Mathlib/m.test(I.SOURCE));
const carry=A.primitive_carry;same("carry.namespace",carry.declared_namespace,"DecimalDigits");same("carry.literal",I.FOUNDATION.slice(carry.offset_utf16,carry.end_utf16),carry.body);same("carry.identity",H.ident(carry.body),carry.identity);
for(const d of S.predicates){const x=A.declarations.find(a=>a.name===d.name);same("supply.body."+d.name,d.whole_body,x.body);same("supply.binders."+d.name,d.binders,x.binders);}
same("supply.forall_scope",S.predicates.find(x=>x.name==="HighOneReentryRestriction").display_scope,"ONE_WHOLE_QUANTIFIED_FIELD");
const main=A.declarations.find(d=>d.name==="one_history_next"),refine=A.declarations.find(d=>d.name==="refine_high_one_with_reentry");
check("same.old_history_first",A.declarations.find(d=>d.name==="HighOneNextData").body.startsWith("HighOneHistoryData W P q h p g u v s j ∧"));
check("same.old_refiner_first",norm(refine.type).startsWith("(HighDirectFlatExitData W P q h p g u v i j ∧ HighOneDepartureRestriction W P q h p g u v i j) ∧"));
check("same.count",refine.body.includes("data.2 highCount positive bounded walk one"));
check("same.no_high_transport",!/\bhigh_ten_to_existing_exit\b|\bdirect_flat_high_to_existing_exit\b/.test(main.body+" "+refine.body));
check("middle.returned_branch",main.body.includes("rcases returned.1.2.2"));
check("middle.a_zero",main.body.includes("(s + 1) 0"));
check("middle.actual_V_conflict",main.body.includes("highMiddle.2.2.2.2.2.1"));
check("room.before_helper",main.body.indexOf("have nextRoom")<main.body.indexOf("have bridge := one_return_from_middle"));
check("helper.no_phase_at_s",!/\(.*state\s*:\s*OneTenPhaseAt/.test(A.declarations.find(d=>d.name==="one_return_from_middle").binders));
check("terminal.full_old_low",main.body.includes("by simpa only [terminal] using exited"));
check("strict.domain_actual_band",main.body.includes("bridge.2.2 nine.1.1"));
check("next_ten_is_conditional",main.body.includes("intro nextTen")&&A.declarations.find(d=>d.name==="HighOneNextData").body.includes("(q (s + 2) = 10 →"));
check("same.original_return_kept",main.body.includes("originalReturn, phase, transported.1, transported.2"));
check("phase.actual_outerU",main.body.includes("have outerU := state.2.2.2.2.2.2.2.1"));
check("phase.actual_outerV",main.body.includes("have outerV := state.2.2.2.2.2.2.2.2.1"));
check("phase.only_rebinding",main.body.includes("simpa only [outerU, outerV] using state"));
check("strict.before_variable",main.body.indexOf("have strict : s + 2 < j")<main.body.indexOf("have transported := one_ten_to_existing_exit"));
same("one.variable_call",(main.body.match(/\bone_ten_to_existing_exit\b/g)||[]).length,1);
check("same.original_j_call",main.body.includes("one_ten_to_existing_exit W P q h p g u v (s + 2) j 1"));
for(const[n,o]of V.adapter_bindings){const a=A.declarations.find(d=>d.name===n),b=A.original_22_parent_callers.find(d=>d.name===o);same("adapter."+n+".binders",a.binders,b.binders);same("adapter."+n+".args",a.args,b.args);check("adapter."+n+".old_first",norm(a.type).startsWith("("+norm(b.type)+") ∧"));same("adapter."+n+".parent_call",(a.body.match(new RegExp("\\b"+o+"\\b","g"))||[]).length,1);}
const peer=JSON.parse(I.VARIABLE_PEER),receipt=JSON.parse(I.VARIABLE_RECEIPT);
same("peer.complete_identity",H.ident(I.VARIABLE_PEER),receipt.complete);same("peer.decision",peer.decision,receipt.decision);
for(const[i,m]of peer.members.entries())same("peer.member."+i,H.ident(m.body),m.identity);
check("peer.source_only",/UNCOMPILED/.test(peer.status));
same("argument.topics",G.topics.length,30);
for(const[k,v]of Object.entries(A.execution))same("execution."+k,v,0);
return{schema:"P196.R436.AUTHOR_SOURCE_DATA_REPORT.v1",source:A.selected.source,public_inventory:[5,83,2],full_inventory:[382,3602,214],total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),checks,mathematical_topics:G.topics.length,status:checks.every(c=>c.pass)?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"CHECK_FINDING",execution:A.execution};
};