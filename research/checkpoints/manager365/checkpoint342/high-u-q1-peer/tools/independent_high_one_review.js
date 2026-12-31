return function (I, M) {
"use strict";
const {H,P}=Function(I.REVIEW_HELPER)();
const stop=I.REVIEW_PARSER_CARRIER.indexOf("\nfunction ");
if(stop<0)throw Error("pinned audit parser boundary missing");
const {A,P:AP}=Function(I.REVIEW_PARSER_CARRIER.slice(0,stop)+";return {A,P};")();
const api=JSON.parse(I.API), inv=JSON.parse(I.INVERSE), supplied=JSON.parse(I.SUPPLY);
const authorComplete=JSON.parse(I.AUTHOR_COMPLETE), authorReceipt=JSON.parse(I.AUTHOR_RECEIPT);
const checks=[];
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const norm=s=>String(s).replace(/\s+/g," ").trim();
function ck(id,pass,detail){checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});}
function same(id,a,b){ck(id,eq(a,b),eq(a,b)?undefined:{actual:a,expected:b});}
const ownerText=new Map(M.inputs.map(x=>[x.identity.git_blob,I[x.role]]));
for(const r of M.inputs){
 const actual=H.ident(I[r.role]);
 for(const k of ["bytes","sha256","git_blob"])same("identity."+r.role+"."+k,actual[k],r.identity[k]);
}
same("complete.record_count",authorComplete.records.length,14);
same("complete.record_count_field",authorComplete.record_count,14);
same("complete.unique_paths",new Set(authorComplete.records.map(r=>r.path)).size,14);
for(const r of authorComplete.records){
 const body=r.content??r.body??r.text;
 same("complete.member."+r.role+".identity",H.ident(body),r.identity);
 same("complete.member."+r.role+".standalone",ownerText.get(r.identity.git_blob),body);
 const receipt=authorReceipt.members.find(x=>x.path===r.path);
 ck("receipt.member."+r.role,!!receipt);
 if(receipt){same("receipt.expected."+r.role,receipt.expected,r.identity);same("receipt.actual."+r.role,receipt.actual,r.identity);same("receipt.match."+r.role,receipt.match,true);}
}
same("receipt.complete",authorReceipt.complete,H.ident(I.AUTHOR_COMPLETE));
same("receipt.source",authorReceipt.source,H.ident(I.SOURCE));
same("receipt.public",authorReceipt.public,H.ident(I.PUBLIC));
same("receipt.full",authorReceipt.full,H.ident(I.FULL));
same("receipt.all_members",authorReceipt.all_members_match,true);
const names=[...I.SOURCE.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z_][A-Za-z0-9_']*)/gm)].map(x=>x[1]);
same("source.names",names,api.declarations.map(d=>d.name));
const declarationList=[...api.declarations,...api.used_contracts,...api.next_boundary.public_contracts,api.next_boundary.private_contract];
same("contract.total",declarationList.length,59);
const actualDecls=[];
for(const d of declarationList){
 const source=ownerText.get(d.owner);ck("contract.owner."+d.qualified,typeof source==="string");
 if(typeof source!=="string")continue;
 const actual=P.apiDecl(source,d.name,d.owner);actualDecls.push(actual);
 for(const key of ["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration"])
  same("contract."+d.qualified+"."+key,actual[key],d[key]);
}
const own=actualDecls.filter(d=>d.owner===api.selected.source.git_blob),pubDecls=own.filter(d=>!d.header.startsWith("private "));
same("source.private_count",own.filter(d=>d.header.startsWith("private ")).length,12);
same("source.public_count",pubDecls.length,7);
same("source.public_arguments",pubDecls.reduce((n,d)=>n+d.arity,0),101);
same("source.public_predicates",pubDecls.filter(d=>d.kind==="def").length,4);
same("source.imports",[...I.SOURCE.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.TwoEntryDirectFlatHighTransport"]);
same("source.options",[...I.SOURCE.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),["autoImplicit false","Elab.async false"]);
same("source.axiom_queries",[...I.SOURCE.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),pubDecls.map(d=>d.name));
ck("source.no_unproved_holes_or_unsupported_tactic",!/\b(?:sorry|admit|unsafe|by_contra)\b|^\s*axiom\s|\bNat\.find\b/m.test(I.SOURCE));
ck("source.no_mathlib_or_linter_suppression",!/^import Mathlib|set_option.*(?:linter|warningAsError).*false/m.test(I.SOURCE));
ck("source.no_reserved_prefix_binder",!/\b(?:have|let|intro)\s+prefix\b|\(\s*prefix\s*:/.test(I.SOURCE));
for(const d of own){
 same("source.ordered_binder_names."+d.name,P.binderArgs(d.binders),d.args);
 if(d.kind==="def")for(const a of d.args)
  ck("source.definition_parameter_used."+d.name+"."+a,new RegExp("\\b"+a.replace(/[.*+?^$()|[\]\\]/g,"\\$&")+"\\b").test(d.body));
}

const pub=A(I.PUBLIC,AP),full=A(I.FULL,AP),parent=A(I.PARENT_FULL,AP);
const bodyKind=b=>b.proof.startsWith("exact Iff.rfl")?"proposition":b.proof.startsWith("exact rfl")?"definition":b.proof.startsWith("funext")?"recursive":b.proof.startsWith("constructor")?"constructor":"theorem";
const count=bs=>[bs.length,bs.reduce((n,b)=>n+b.args.length,0),bs.filter(b=>bodyKind(b)!=="theorem").length];
same("audit.public.inventory",count(pub),[7,101,4]);
same("audit.full.inventory",count(full),[373,3451,210]);
same("audit.parent.inventory",count(parent),[366,3350,206]);
same("audit.full.body_breakdown",
 ["proposition","definition","recursive","constructor","theorem"].map(k=>full.filter(b=>bodyKind(b)===k).length),[184,20,5,1,163]);
for(const [label,body,blocks]of [["public",I.PUBLIC,pub],["full",I.FULL,full]]){
 same("audit."+label+".queries",[...body.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),blocks.map(b=>b.query));
 same("audit."+label+".unique_queries",new Set(blocks.map(b=>b.query)).size,blocks.length);
 ck("audit."+label+".self_import",body.startsWith("import P196.Direct196Nongrowth.TwoEntryDirectFlatHighOneReturn\n"));
 ck("audit."+label+".no_selector_as_namespace",!/^open\s*\(/m.test(body));
 ck("audit."+label+".no_unsupported_carry_owner",!/\bFoldedDecimal\.carry\b/.test(body));
}
for(let k=0;k<parent.length;k++){
 same("audit.inherited."+k+".query",full[k].query,parent[k].query);
 same("audit.inherited."+k+".assertion",full[k].block,parent[k].block);
 same("audit.inherited."+k+".ordered_arguments",full[k].args,parent[k].args);
}
const fullBy=new Map(full.map(b=>[b.query,b])),publicBy=new Map(pub.map(b=>[b.query,b]));
const auditDecls=[...pubDecls,...actualDecls.filter(d=>api.used_contracts.some(x=>x.qualified===d.qualified)),...actualDecls.filter(d=>api.next_boundary.public_contracts.some(x=>x.qualified===d.qualified))];
same("audit.verified_owner_contract_count",auditDecls.length,46);
for(const d of auditDecls){
 const b=fullBy.get(d.qualified);ck("audit.exists."+d.qualified,!!b);if(!b)continue;
 same("audit.binders."+d.qualified,norm(b.binders),norm(d.binders));
 same("audit.arguments."+d.qualified,b.args,d.args);
 const expected=d.kind==="theorem"?d.type:d.qualified+" "+d.args.join(" ")+(d.type==="Prop"?" ↔ ":" = ")+"("+d.body+")";
 same("audit.complete_type."+d.qualified,norm(b.type),norm(expected));
 const proof=d.kind==="theorem"?"exact "+d.qualified+" "+d.args.join(" "):d.type==="Prop"?"exact Iff.rfl":"exact rfl";
 same("audit.complete_call."+d.qualified,norm(b.proof).replace(/^exact @/,"exact "),norm(proof));
 ck("audit.owner_open_before_assertion."+d.qualified,b.opens.includes(d.namespace));
 if(d.owner===api.selected.source.git_blob)same("audit.public_full_identity."+d.name,publicBy.get(d.qualified)?.block,b.block);
}
same("audit.appended_queries",full.slice(parent.length).map(b=>b.query),pub.map(b=>b.query));
same("inverse.source_preimage",inv.source.preimage.content,"");
same("inverse.source_postimage",inv.source.postimage.content,I.SOURCE);
same("inverse.source_postimage_identity",H.ident(inv.source.postimage.content),inv.source.postimage.identity);
same("inverse.full_forward",inv.audit.full_inverse.prefix+I.PARENT_FULL+inv.audit.full_inverse.suffix,I.FULL);
ck("inverse.full_prefix",I.FULL.startsWith(inv.audit.full_inverse.prefix));
ck("inverse.full_suffix",I.FULL.endsWith(inv.audit.full_inverse.suffix));
same("inverse.full_reverse",I.FULL.slice(inv.audit.full_inverse.prefix.length,I.FULL.length-inv.audit.full_inverse.suffix.length),I.PARENT_FULL);
same("inverse.parent_identity",H.ident(I.PARENT_FULL),inv.audit.parent);
same("copies.count",api.copied_private.length,10);
for(const c of api.copied_private){
 const donor=ownerText.get(c.owner.git_blob);
 same("copy."+c.name+".donor_slice",donor.slice(c.owner_offset_utf16,c.owner_offset_utf16+c.declaration.length),c.declaration);
 same("copy."+c.name+".selected_slice",I.SOURCE.slice(c.selected_offset_utf16,c.selected_offset_utf16+c.declaration.length),c.declaration);
 same("copy."+c.name+".complete_declaration",P.apiDecl(donor,c.name,c.owner.git_blob).declaration,P.apiDecl(I.SOURCE,c.name,api.selected.source.git_blob).declaration);
 same("copy."+c.name+".identity",H.ident(c.declaration),c.identity);
 same("copy."+c.name+".inverse",inv.literal_private_copies.find(x=>x.name===c.name),c);
}
for(const [n,a]of [inv.private_bridge_adaptation,...inv.endpoint_adaptations].entries()){
 ck("adaptation."+n+".original",ownerText.get(a.owner.git_blob).includes(a.original));
 ck("adaptation."+n+".new",I.SOURCE.includes(a.new));
}
const carry=api.primitive_carry;
same("carry.canonical_namespace",carry.declared_namespace,"DecimalDigits");
same("carry.owner_span",I.FOUNDATION.slice(carry.offset_utf16,carry.end_utf16),carry.body);
same("carry.owner_identity",H.ident(carry.body),carry.identity);
const carryAudit=fullBy.get("DecimalDigits.carry");
ck("carry.full_recursive_query",!!carryAudit&&carryAudit.proof==="funext n\n  cases n <;> rfl");
ck("carry.no_false_owner",!carryAudit.block.includes("FoldedDecimal.carry"));
const made=Function(I.GENERATOR)()({HELPERS:I.HELPERS,SOURCE:I.SOURCE,PARENT_FULL:I.PARENT_FULL});
same("generator.public_exact",made.PUBLIC,I.PUBLIC);same("generator.full_exact",made.FULL,I.FULL);
const d=n=>actualDecls.find(x=>x.owner===api.selected.source.git_blob&&x.name===n);
const central=d("refine_high_exit_with_one_return"),bridge=d("high_middle_one_departure");
same("central.arity",central.arity,19);
ck("central.whole_parent_first",norm(central.type).startsWith("HighDirectFlatExitData W P q h p g u v i j ∧"));
ck("central.retained_parent_value",central.body.includes("have retained := data")&&central.body.includes("refine ⟨retained, ?_⟩"));
ck("central.supplied_count_walk",central.body.includes("walk (count - 1) (by omega)"));
ck("central.last_index",central.body.includes("i + 2 * (count - 1) + 1 = s - 1"));
ck("central.original_exited",central.body.includes("exitSmall : g j ≤ 4 := exited.1.1.1"));
ck("central.current_room_before_bridge",central.body.indexOf("have sRoom")<central.body.indexOf("high_middle_one_departure"));
ck("central.strict_from_actual_g",central.body.includes("gNine : g s = 9 := band.1.1.1")&&central.body.includes("rw [same] at gNine"));
ck("central.next_room_before_maps",central.body.indexOf("have nextRoom")<central.body.indexOf("have cells := physical_cells"));
ck("central.following_strict_from_actual_g",central.body.includes("have nextStrict : s + 1 < j")&&central.body.includes("rw [same] at g9"));
ck("central.original_before_restricted",central.body.includes("exact before t (by dsimp [s] at lower ⊢; omega) upper"));
ck("central.full_next_state",central.body.includes("H4NineAt W P q h p g u v (s + 1) 8 9 9 0 1 0 1"));
same("central.direct_flat_call_count",(central.body.match(/\bdirect_flat_uv_return\b/g)||[]).length,1);
ck("central.no_parent_constructor_rerun",!/\bhigh_ten_to_existing_exit\b|\bdirect_flat_high_to_existing_exit\b/.test(central.body));
ck("central.full_return_retained",central.body.includes("exact ⟨keptDeparture, nextStrict, followingRecord, returned⟩"));
ck("bridge.original_middle_retained",bridge.body.includes("have saved := middle")&&bridge.body.includes("exact ⟨saved, cells"));
ck("bridge.actual_ordinary_one_one",bridge.body.includes("rw [uv s room, ul] at uc")&&bridge.body.includes("rw [vq s room, vl, one] at vc"));
ck("bridge.full_guard_for_band",bridge.body.includes("nine_band_step P g (s - 1) ag gend guard"));
ck("central.full_guard_for_band",central.body.includes("nine_band_step P g s ag gend guard"));
const uv=d("high_one_uv_cells");
same("uv.full_premises",uv.binders,"(u v m n ul ub vl vb : Nat)\n    (uc : Cell u v 1 m ul ub) (vc : Cell v 1 1 n vl vb)");
same("uv.full_conclusion",norm(uv.type),"u + 1 = 10 * m + 5 * n ∧ v = 10 * n ∧ ul = m ∧ ub = 1 ∧ vl = n ∧ vb = 0");
ck("uv.no_old_zero_inlet_call",!/\b(?:one_uv_cells|after_one_uv_cells)\b/.test(I.SOURCE));
for(const [newName,parentName]of [["high_ten_with_one_return","high_ten_to_existing_exit"],["direct_flat_high_with_one_return","direct_flat_high_to_existing_exit"]]){
 const fresh=d(newName),old=actualDecls.find(x=>x.name===parentName);
 same("adapter."+newName+".binders",fresh.binders,old.binders);
 same("adapter."+newName+".arguments",fresh.args,old.args);
 same("adapter."+newName+".arity",fresh.arity,22);
 ck("adapter."+newName+".whole_result_first",norm(fresh.type).startsWith("("+norm(old.type)+") ∧"));
 same("adapter."+newName+".one_parent_call",(fresh.body.match(new RegExp("\\b"+parentName+"\\b","g"))||[]).length,1);
 ck("adapter."+newName+".retained_value",fresh.body.includes("have retained :=")&&fresh.body.includes("⟨retained,"));
}
for(const f of supplied.new_predicate_fields){const decl=d(f.name);same("supply."+f.name+".body",f.body,decl.body);same("supply."+f.name+".binders",f.binders,decl.binders);}
const r=d("HighOneDepartureRestriction");
ck("restriction.universal_same_count",r.body.startsWith("∀ count, 0 < count → i + 2 * count ≤ j →"));
ck("restriction.original_q_one_guard",r.body.includes("HighDirectFlatWalk W P q h p g u v i j count →\n    q (i + 2 * count) = 1 →"));
ck("following.reflected_one_zero",d("HighOneFollowingAt").body.includes("carry u (W - (s + 1)) = 1")&&d("HighOneFollowingAt").body.includes("carry v (W - (s + 1)) = 0"));
ck("following.complete_return",d("HighOneHistoryData").body.endsWith("DirectFlatUVReturnData W P q h p g u v (s + 1) j"));
same("boundary.guard_still_conditional",api.next_boundary.unresolved_guard,"q (s + 2) = 10");
same("boundary.middle_parameters",api.next_boundary.substitution,{middle_index:"s + 1",owner_i:"s",a:"0",m:"carry u (s + 1)",n:"carry v (s + 1)"});
ck("boundary.private_visibility_retained",api.next_boundary.private_contract.header.startsWith("private theorem one_return_from_middle"));
ck("boundary.no_new_consumer_call",!/\bone_return_from_middle\b|\bone_ten_two_step\b/.test(I.SOURCE));
const pp=JSON.parse(I.PARENT_PEER_DECISION),pr=JSON.parse(I.PARENT_PEER_RECEIPT);
same("parent_peer.status",pp.status,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
same("parent_peer.selected_source",pp.selected.source.git_blob,"eac1f74a7b521bca512c9fd89c3519f4d7717e35");
ck("parent_peer.receipt_binding",I.PARENT_PEER_RECEIPT.includes("f51d288e2ae825f6f400c74caa85f1fa78629c43")&&I.PARENT_PEER_RECEIPT.includes("795f5d9b38d5227c74e1fe8a4e7f906123460172"));
same("history.pending_at_author_seal",JSON.parse(I.AUTHOR_HISTORY).dependency_scope.new_independent_peer.status,"PENDING_AT_AUTHOR_SEAL");
const authorM=JSON.parse(I.AUTHOR_INPUTS),authorI=Object.fromEntries(authorM.inputs.map(x=>[x.role,I[x.role]]));
const reproduced=Function(I.AUTHOR_CHECKER)()(authorI,authorM), serialized=JSON.stringify(reproduced,null,2)+"\n";
same("author.report.reproduced_bytes",serialized,I.AUTHOR_REPORT);
same("author.report.total",reproduced.total,1917);same("author.report.passed",reproduced.passed,1917);
same("author.report.failures",reproduced.failed,[]);
for(const [key,value]of Object.entries(api.execution))if(typeof value==="number")same("author.execution."+key,value,0);
const failed=checks.filter(x=>!x.pass);
return {
 schema:"P196.R390.HIGH_ONE_INDEPENDENT_SOURCE_DATA_REPORT.v1",
 selected:api.selected,
 independent_contracts:59,
 imported_or_public_audit_contracts:46,
 public_inventory:[7,101,4],full_inventory:[373,3451,210],
 body_assertion_convention:"210 complete bodies:184 Iff.rfl,20 exact rfl,5 recursive funext,1 constructor.",
 total:checks.length,passed:checks.length-failed.length,failed,checks,
 author_reproduction:{total:1917,passed:1917,byte_exact:serialized===I.AUTHOR_REPORT,identity:H.ident(serialized)},
 status:failed.length?"CHANGES_REQUESTED_SOURCE_OR_OBSERVER":"PASS_SOURCE_DATA_ONLY_UNCOMPILED",
 execution:{javascript_data_checker:true,lean:0,lean_parser:0,native:0,host:0,provider:0,ref:0,enumeration:0},
 limitation:"These executed text/DATA comparisons are independent of the separately recorded mathematical/source inspection; no elaboration, kernel admission or whole-import readiness is inferred."
};
};