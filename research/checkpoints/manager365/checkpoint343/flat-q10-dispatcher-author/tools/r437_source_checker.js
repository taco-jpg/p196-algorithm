return function(I,M){
"use strict";
const Z=JSON.parse(I.HELPERS),H=Function(Z.H)(),E=Function(Z.E+";return {apiDecl,binderArgs};")(),R=Function(Z.R+";return {maskLeanPreservingLength,topBoundary};")(),P=Function(I.PARSER)();
const A=JSON.parse(I.API),V=JSON.parse(I.INVERSE),S=JSON.parse(I.SUPPLY),G=JSON.parse(I.ARGUMENT),D=JSON.parse(I.RESIDUAL),checks=[];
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
same("inventory.public",inventory(pub),[3,38,2]);same("inventory.full",inventory(full),[373,3456,210]);same("inventory.parent",inventory(parent),[366,3350,206]);same("inventory.variable",inventory(other),[324,2817,181]);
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
same("source.imports",[...I.SOURCE.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport","P196.Direct196Nongrowth.TwoEntryDirectFlatHighTransport","P196.Direct196Nongrowth.TwoEntryTenOneVariableTransport"]);
same("source.options",[...I.SOURCE.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]);
same("source.queries",[...I.SOURCE.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),A.declarations.filter(d=>!d.header.startsWith("private ")).map(d=>d.name));
check("source.no_holes",!/\b(?:sorry|admit|unsafe|axiom|by_contra)\b|Nat\.find/.test(R.maskLeanPreservingLength(I.SOURCE).replace(/^#print axioms.*$/gm,"")));
check("source.no_mathlib",!/^import Mathlib/m.test(I.SOURCE));
const carry=A.primitive_carry;same("carry.namespace",carry.declared_namespace,"DecimalDigits");same("carry.literal",I.FOUNDATION.slice(carry.offset_utf16,carry.end_utf16),carry.body);same("carry.identity",H.ident(carry.body),carry.identity);
for(const d of S.predicates){const x=A.declarations.find(a=>a.name===d.name);same("supply.body."+d.name,d.whole_body,x.body);same("supply.binders."+d.name,d.binders,x.binders);}

const main=A.declarations.find(d=>d.name==="direct_flat_ten_to_existing_exit"),input=A.declarations.find(d=>d.name==="ActualDirectFlatTenInput"),output=A.declarations.find(d=>d.name==="ActualDirectFlatTenTransportData");
same("public.contract_count",pub.length,3);same("main.arity",main.arity,18);same("private.literal_count",A.copied_private.length,6);same("used.contract_count",A.used_contracts.length,50);
check("whole_input.first",output.body.startsWith("ActualDirectFlatTenInput W P q h p g u v i j ∧"));
check("whole_input.retained",main.body.includes("have retained := supplied")&&main.body.includes("refine ⟨retained, ?_⟩"));
check("actual_UV.projection",main.body.includes("have actualUV := cells.2.2.1"));
check("actual_Q.projection",main.body.includes("have qCell := cells.2.2.2.1"));
check("actual_U.cell",main.body.includes(":= actualUV.1"));
check("actual_V.cell",main.body.includes(":= actualUV.2.1"));
for(const [label,span] of [["a","have aBound : carry u i ≤ 1 := uc.2.1"],["b","have bBound : carry v i ≤ 1 := vc.2.1"],["m","have mBound : carry u (W - i) ≤ 1 := uc.2.2.1"],["n","have nBound : carry v (W - i) ≤ 1 := vc.2.2.1"]])check("actual.bit_bound."+label,main.body.includes(span));
check("q.quotient_rewrite",main.body.includes("rw [ten] at qLow qReflected"));
check("q.ordinary",main.body.includes("have qOut : carry q (i + 1) = 1 := by omega"));
check("q.reflected",main.body.includes("have qBack : carry q (W - i) = 1 := by omega"));
check("strict.actual_gnine",main.body.includes("have gNine : g i = 9 := growing.1.1.1"));
check("strict.actual_low",main.body.includes("have exitSmall : g j ≤ 4 := exited.1.1.1"));
check("strict.before_branch",main.body.indexOf("have later : i < j")<main.body.indexOf("by_cases vZero"));
check("branches.actual_v",main.body.includes("by_cases vZero : carry v i = 0"));
check("branches.actual_u",main.body.includes("by_cases uZero : carry u i = 0"));
check("branches.v_one",main.body.includes("have vOne : carry v i = 1 := by omega"));
check("branches.u_one",main.body.includes("have uOne : carry u i = 1 := by omega"));
for(const branch of S.branches){
 const consumerName=branch.tag==="V_ZERO"?"one_ten_to_existing_exit":branch.tag==="U_ZERO_V_ONE"?"ten_phase_to_existing_exit":"high_ten_to_existing_exit";
 const dc=A.used_contracts.find(d=>d.name===consumerName);
 same("supply.consumer_header."+branch.tag,branch.consumer,dc.header);
 check("supply.actual_call."+branch.tag,norm(main.body).includes(norm(branch.call)));
 same("consumer.once."+branch.tag,(main.body.match(new RegExp("\\b"+consumerName+"\\b","g"))||[]).length,1);
 check("supply.full_state."+branch.tag,A.used_contracts.some(d=>d.declaration===branch.state));
 check("helper.branch."+branch.tag,main.body.includes(branch.helper));
}
check("one.full_state_actual_parameters",main.body.includes("have state : OneTenPhaseAt W P q h p g u v i (carry u i)"));
check("one.outcome_whole",main.body.includes("Or.inl ⟨vZero, state, transported.1, transported.2⟩"));
check("ten.outcome_whole",main.body.includes("Or.inr (Or.inl ⟨vOne, uZero, transported.1, transported.2⟩)"));
check("high.outcome_whole",main.body.includes("Or.inr (Or.inr ⟨vOne, uOne, state, transported.1, transported.2⟩)"));
check("high.actual_parameter_rewrite_V",main.body.includes("simpa only [vOut] using vValue"));
check("high.actual_parameter_rewrite_U",main.body.includes("simpa only [uOut, vOut] using uValue"));
check("high.full_cells_retained",main.body.includes("refine ⟨flat, growing, cells, ten, qOut, qBack, uOne, vOne,"));
same("source.no_new_scalar_math_names",names.slice(0,6),["Cell","zero_ordinary_cell","one_return_cells","phase_uv_return","cell_equal_outgoing_of_output_ne_nine","high_uv_ten_cells"]);
same("supply.input_literal",S.input_retention.first_field,input.declaration);
same("residual.entry_literal",D.entry_contract,input.declaration);
same("residual.dispatcher_literal",D.dispatcher_header,main.header);
same("residual.three_outputs",D.outputs.length,3);
for(const branch of D.outputs){
 for(const field of ["state","walk","exit"])check("residual.full_"+field+"."+branch.mode,A.used_contracts.some(d=>d.declaration===branch[field]));
 check("residual.terminal_obligation."+branch.mode,typeof branch.terminal_obligation==="string"&&branch.terminal_obligation.length>20);
 check("residual.strict_obligation."+branch.mode,typeof branch.strict_obligation==="string"&&branch.strict_obligation.length>80);
}
for(const [i,b]of D.outputs[2].known_consumers.entries()){
 const body=sourceBySHA.get(b.source.git_blob);check("residual.known_owner."+i,typeof body==="string");if(typeof body!=="string")continue;
 const m=/^(?:private )?theorem ([A-Za-z_][A-Za-z0-9_']*)/.exec(b.contract);check("residual.known_name."+i,!!m);if(m)same("residual.known_header."+i,E.apiDecl(body,m[1],b.source.git_blob).header,b.contract);
 if(b.result_predicate){const n=/^def ([A-Za-z_][A-Za-z0-9_']*)/.exec(b.result_predicate);const d=E.apiDecl(body,n[1],b.source.git_blob);same("residual.known_predicate."+i,clean(d.declaration),b.result_predicate);}
}
same("residual.no_cycle_claim",D.complete_cycle_claim,false);
check("residual.full_entry_required",D.needed_reentry.includes("entire literal ActualDirectFlatTenInput")&&D.needed_reentry.includes("H4CellsAt"));
check("residual.progress_explicit",D.needed_progress.includes("typed transition certificate")&&D.needed_progress.includes("decrease"));
check("residual.no_admission_claim",D.admission_boundary.includes("no new native admission"));
const peer=JSON.parse(I.VARIABLE_PEER),receipt=JSON.parse(I.VARIABLE_RECEIPT);
same("peer.complete_identity",H.ident(I.VARIABLE_PEER),receipt.complete);same("peer.decision",peer.decision,receipt.decision);
for(const[i,m]of peer.members.entries())same("peer.member."+i,H.ident(m.body),m.identity);
check("peer.source_only",/UNCOMPILED/.test(peer.status));
same("argument.topics",G.topics.length,30);
for(const[k,v]of Object.entries(A.execution))same("execution."+k,v,0);
return{schema:"P196.R437.AUTHOR_SOURCE_DATA_REPORT.v1",source:A.selected.source,public_inventory:[3,38,2],full_inventory:[373,3456,210],total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),checks,mathematical_topics:G.topics.length,status:checks.every(c=>c.pass)?"PASS_SOURCE_DATA_ONLY_UNCOMPILED":"CHECK_FINDING",execution:A.execution};
};