return function(I,M){
"use strict";
const Z=JSON.parse(I.HELPERS),H=Function(Z.H)(),E=Function(Z.E+";return {apiDecl,binderArgs};")(),R=Function(Z.R+";return {maskLeanPreservingLength,topBoundary};")(),P=Function(I.PARSER)();
const A=JSON.parse(I.API),V=JSON.parse(I.INVERSE),S=JSON.parse(I.SUPPLY),G=JSON.parse(I.ARGUMENT),checks=[];
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const clean=s=>s.slice(0,R.maskLeanPreservingLength(s).trimEnd().length).trimEnd();
const norm=s=>R.maskLeanPreservingLength(s).replace(/\s+/g," ").trim();
function check(id,ok,detail){checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});}
function same(id,a,b){check(id,eq(a,b),eq(a,b)?undefined:{actual:a,expected:b});}
for(const row of M.inputs){const id=H.ident(I[row.role]);for(const k of ["bytes","sha256","git_blob"])same("input."+row.role+"."+k,id[k],row.identity[k]);}
const sourceBySHA=new Map(M.inputs.map(r=>[r.identity.git_blob,I[r.role]]));
const names=[...I.SOURCE.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z_][A-Za-z0-9_']*)/gm)].map(m=>m[1]);
same("own.names",names,A.declarations.map(d=>d.name));
for(const d of [...A.declarations,...A.used_contracts,...A.next_boundary.public_contracts,A.next_boundary.private_contract]){
 const owner=sourceBySHA.get(d.owner);check("owner.exists."+d.qualified,typeof owner==="string");if(typeof owner!=="string")continue;
 const x=E.apiDecl(owner,d.name,d.owner);x.body=clean(x.body);x.declaration=clean(x.declaration);
 for(const key of ["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration"])same("declaration."+d.qualified+"."+key,x[key],d[key]);
}
const pub=P.blocks(I.PUBLIC),full=P.blocks(I.FULL),parent=P.blocks(I.PARENT_FULL),bodyCount=bs=>bs.filter(b=>/^(?:exact Iff\.rfl|exact rfl|funext\b|constructor\b)/.test(b.proof)).length;
same("inventory.public",[pub.length,pub.reduce((n,b)=>n+b.args.length,0),bodyCount(pub)],[7,101,4]);
same("inventory.full",[full.length,full.reduce((n,b)=>n+b.args.length,0),bodyCount(full)],[373,3451,210]);
same("inventory.parent",[parent.length,parent.reduce((n,b)=>n+b.args.length,0),bodyCount(parent)],[366,3350,206]);
const fullMap=new Map(full.map(b=>[b.query,b])),publicMap=new Map(pub.map(b=>[b.query,b]));
same("audit.queries.unique",fullMap.size,full.length);
for(const [i,b]of parent.entries()){same("inherited."+i+".query",full[i].query,b.query);same("inherited."+i+".complete_assertion",full[i].block,b.block);}
const auditable=[...A.declarations.filter(d=>!d.header.startsWith("private ")),...A.used_contracts,...A.next_boundary.public_contracts];
for(const d of auditable){
 const b=fullMap.get(d.qualified);check("audit.exists."+d.qualified,!!b);if(!b)continue;
 same("audit.binders."+d.qualified,norm(b.binders),norm(d.binders));same("audit.ordered_arguments."+d.qualified,b.args,d.args);
 const expected=d.kind==="theorem"?d.type:d.qualified+" "+d.args.join(" ")+(d.type==="Prop"?" ↔ ":" = ")+"("+d.body+")";
 same("audit.full_type_or_body."+d.qualified,norm(b.type),norm(expected));
 if(d.kind==="theorem")same("audit.application."+d.qualified,b.proof.replace(/^exact @?/,""),d.qualified+" "+d.args.join(" "));
 else same("audit.reflexivity."+d.qualified,b.proof,d.type==="Prop"?"exact Iff.rfl":"exact rfl");
 if(d.owner===A.selected.source.git_blob){same("public.full_copy."+d.name,publicMap.get(d.qualified)?.block,b.block);}
 check("audit.namespace."+d.qualified,b.opens.includes(d.namespace),{owner_namespace:d.namespace});
}
const generated=Function(I.GENERATOR)()({HELPERS:I.HELPERS,SOURCE:I.SOURCE,PARENT_FULL:I.PARENT_FULL});
same("generator.public",generated.PUBLIC,I.PUBLIC);same("generator.full",generated.FULL,I.FULL);
same("inverse.source",V.source.postimage.content,I.SOURCE);same("inverse.preimage",V.source.preimage.content,"");
same("inverse.source_hash",H.ident(V.source.postimage.content),V.source.postimage.identity);
same("inverse.full_forward",V.audit.full_inverse.prefix+I.PARENT_FULL+V.audit.full_inverse.suffix,I.FULL);
const stripped=I.FULL.slice(V.audit.full_inverse.prefix.length,I.FULL.length-V.audit.full_inverse.suffix.length);
same("inverse.full_reverse",stripped,I.PARENT_FULL);same("inverse.parent_hash",H.ident(stripped),V.audit.parent);
for(const c of A.copied_private){
 const src=sourceBySHA.get(c.owner.git_blob);check("copy.owner."+c.name,typeof src==="string");if(typeof src!=="string")continue;
 same("copy.original_span."+c.name,src.slice(c.owner_offset_utf16,c.owner_offset_utf16+c.declaration.length),c.declaration);
 same("copy.selected_span."+c.name,I.SOURCE.slice(c.selected_offset_utf16,c.selected_offset_utf16+c.declaration.length),c.declaration);
 same("copy.identity."+c.name,H.ident(c.declaration),c.identity);
 same("copy.inverse_record."+c.name,V.literal_private_copies.find(x=>x.name===c.name),c);
}
const adaptations=[V.private_bridge_adaptation,...V.endpoint_adaptations];
for(const [i,a]of adaptations.entries()){check("adaptation."+i+".original",sourceBySHA.get(a.owner.git_blob)?.includes(a.original));check("adaptation."+i+".new",I.SOURCE.includes(a.new));}
same("source.imports",[...I.SOURCE.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryDirectFlatHighTransport"]);
same("source.options",[...I.SOURCE.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]);
same("source.queries",[...I.SOURCE.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),A.declarations.filter(d=>!d.header.startsWith("private ")).map(d=>d.name));
check("source.no_holes",!/\b(?:sorry|admit|unsafe|axiom|by_contra)\b|Nat\.find/.test(R.maskLeanPreservingLength(I.SOURCE).replace(/^#print axioms.*$/gm,"")));
check("source.no_mathlib",!/^import Mathlib/m.test(I.SOURCE));
const carry=A.primitive_carry;check("carry.owner_namespace",carry.declared_namespace==="DecimalDigits");same("carry.literal_owner",I.FOUNDATION.slice(carry.offset_utf16,carry.end_utf16),carry.body);same("carry.hash",H.ident(carry.body),carry.identity);
for(const field of S.new_predicate_fields){const d=A.declarations.find(x=>x.name===field.name);same("supply.body."+field.name,field.body,d.body);same("supply.binders."+field.name,field.binders,d.binders);}
const quantified=S.new_predicate_fields.find(x=>x.name==="HighOneDepartureRestriction");
same("supply.quantified.one_whole_field",quantified.fields.length,1);same("supply.quantified.full_scope",quantified.fields[0].text,quantified.body);
const one=A.declarations.find(x=>x.name==="refine_high_exit_with_one_return");
check("same.parent_first",one.type.startsWith("HighDirectFlatExitData W P q h p g u v i j ∧"));
check("same.retain_old",one.body.includes("have retained := data")&&one.body.includes("refine ⟨retained, ?_⟩"));
check("same.count_selection",one.body.includes("walk (count - 1) (by omega)"));
check("same.index_identity",one.body.includes("i + 2 * (count - 1) + 1 = s - 1"));
check("same.no_transport_rerun",!/high_ten_to_existing_exit|direct_flat_high_to_existing_exit/.test(one.body));
same("same.direct_return_once",(one.body.match(/\bdirect_flat_uv_return\b/g)||[]).length,1);
check("room.before_next_cells",one.body.indexOf("have nextRoom")<one.body.indexOf("have cells := physical_cells"));
check("strict.before_return",one.body.indexOf("have nextStrict")<one.body.indexOf("have returned := direct_flat_uv_return"));
check("true_uv.return_inverse",one.body.includes("have inverse := returned.1.2.1"));
check("true_uv.outlets",one.body.includes("have uAfter : carry u (s + 1 + 1) = 1")&&one.body.includes("have vAfter : carry v (s + 1 + 1) = 0"));
for(const [newName,oldName]of S.preserved_parent.adapter_parent_calls){const n=A.declarations.find(d=>d.name===newName),o=A.used_contracts.find(d=>d.name===oldName);same("adapter."+newName+".all_binders",n.binders,o.binders);same("adapter."+newName+".all_args",n.args,o.args);check("adapter."+newName+".old_first",norm(n.type).startsWith("("+norm(o.type)+") ∧"));same("adapter."+newName+".one_parent_call",(n.body.match(new RegExp("\\b"+oldName+"\\b","g"))||[]).length,1);}
const uv=A.declarations.find(x=>x.name==="high_one_uv_cells");
check("uv.true_inlets",uv.binders.includes("(uc : Cell u v 1 m ul ub) (vc : Cell v 1 1 n vl vb)"));
check("uv.positive_offset",uv.type.includes("u + 1 = 10 * m + 5 * n"));
check("uv.inner_correlation",uv.type.includes("ul = m ∧ ub = 1 ∧ vl = n ∧ vb = 0"));
for(const token of ["one_uv_cells","after_one_uv_cells"])check("no_old_uv_copy."+token,!new RegExp("\\b"+token+"\\b").test(I.SOURCE));
same("boundary.public_count",A.next_boundary.public_contracts.length,7);check("boundary.private_qualified",A.next_boundary.private_contract.header.startsWith("private theorem one_return_from_middle"));
same("boundary.unforced_guard",A.next_boundary.unresolved_guard,"q (s + 2) = 10");
check("boundary.no_extra_source",!/\bone_return_from_middle\b|\bone_ten_two_step\b/.test(I.SOURCE));
same("argument.topic_count",G.topics.length,32);
for(const [k,v]of Object.entries(A.execution))if(typeof v==="number")same("execution."+k,v,0);
return{schema:"P196.R435.AUTHOR_SOURCE_DATA_REPORT.v1",source:A.selected.source,public_inventory:[7,101,4],full_inventory:[373,3451,210],total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),checks,mathematical_topics:G.topics.length,status:checks.every(c=>c.pass)?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"CHECK_FINDING",execution:A.execution};
};