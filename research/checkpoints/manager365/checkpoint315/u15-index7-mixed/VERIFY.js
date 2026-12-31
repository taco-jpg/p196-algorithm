"use strict";
return function(I,H,S,G){
 const checks=[];const add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ds=S.scan(I.source).filter(d=>!d.private),old=S.scan(I.parent).filter(d=>!d.private);
 const md=S.scan(I.mixed_source).filter(d=>!d.private),newNames=I.api.new_public_names,nd=ds.filter(d=>newNames.includes(d.qualified));
 const by=(list,n)=>list.find(d=>d.name===n);
 const qs=s=>[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);
 add("selected_source_hash",eq(H.ident(I.source),I.source_identity),I.source_identity.git_blob);
 add("parent_source_hash",eq(H.ident(I.parent),I.parent_identity),I.parent_identity.git_blob);
 add("mixed_source_hash",eq(H.ident(I.mixed_source),I.mixed_identity),I.mixed_identity.git_blob);
 add("source_public_inventory",ds.length===12&&ds.reduce((n,d)=>n+d.arity,0)===96&&ds.filter(d=>d.kind==="def").length===6,I.inventory.all_public);
 add("new_public_inventory",nd.length===6&&nd.reduce((n,d)=>n+d.arity,0)===48&&nd.filter(d=>d.kind==="def").length===3,I.inventory.new_public);
 add("mixed_imported_inventory",md.length===6&&md.reduce((n,d)=>n+d.arity,0)===43&&md.filter(d=>d.kind==="def").length===5,I.inventory.added_imported);
 for(const o of old){
  const n=by(ds,o.name);
  add("parent_header_literal."+o.name,n?.header===o.header);
  add("parent_body_literal."+o.name,n?.body===o.body);
  add("parent_declaration_literal."+o.name,n?.declaration===o.declaration);
 }
 let f=I.parent;
 for(const [n,sp]of I.inverse.source.ordered_spans.entries()){
  add("forward_span."+n,f.slice(sp.offset,sp.offset+sp.before.length)===sp.before);
  f=f.slice(0,sp.offset)+sp.after+f.slice(sp.offset+sp.before.length);
 }
 add("whole_forward_inverse_source",f===I.source);
 let b=I.source;
 for(const [n,sp]of [...I.inverse.source.ordered_spans].reverse().entries()){
  add("backward_span."+n,b.slice(sp.offset,sp.offset+sp.after.length)===sp.after);
  b=b.slice(0,sp.offset)+sp.before+b.slice(sp.offset+sp.after.length);
 }
 add("whole_backward_inverse_source",b===I.parent);
 const own="import P196.Direct196Nongrowth.TwoEntryActualTenEightResidualReturns\n\n";
 add("full_public_audit_reproduced",I.public_audit===own+G.section(ds));
 add("delta_audit_reproduced",I.delta_audit===own+G.section(nd));
 add("mixed_audit_reproduced",I.imported_audit===own+G.section(md));
 add("whole_imported_audit_reproduced",I.full_audit===I.inherited_audit+"\n\n"+G.section(md)+"\n"+G.section(nd));
 const fullq=qs(I.full_audit);
 add("full_unique_queries",fullq.length===235&&new Set(fullq).size===235,{queries:fullq.length,unique:new Set(fullq).size});
 add("full_example_count",(I.full_audit.match(/^example\b/gm)||[]).length===235);
 add("full_argument_arithmetic",1722+md.reduce((n,d)=>n+d.arity,0)+nd.reduce((n,d)=>n+d.arity,0)===1813);
 add("full_body_arithmetic",121+md.filter(d=>d.kind==="def").length+nd.filter(d=>d.kind==="def").length===129);
 add("declared_carry_owner_only",!/\bFoldedDecimal\.carry\b/.test(I.full_audit)&&I.full_audit.includes("#print axioms DecimalDigits.carry"));
 for(const d of ds){
  const a=I.api.public.find(x=>x.qualified===d.qualified);
  add("API_header."+d.name,a?.header===d.header);
  add("API_args."+d.name,eq(a?.args,d.args));
  add("API_body."+d.name,a?.body===d.body);
 }
 for(const d of md){
  const a=I.api.used_mixed_declarations.find(x=>x.qualified===d.qualified);
  add("mixed_owner_header."+d.name,a?.header===d.header);
  add("mixed_owner_body."+d.name,a?.body===d.body);
  add("mixed_owner_args."+d.name,eq(a?.args,d.args));
  const sec=G.section([d]),pos=sec.indexOf("example");
  add("mixed_namespace_before_example."+d.name,sec.slice(0,pos).includes("open "+d.namespace));
 }
 add("mixed_inline_let_delimited",by(md,"MixedLowFollowingData").body.startsWith("let j := i + 1;"));
 const same=by(ds,"eight_all_low_return_from_ports").body;
 add("old_port_result_retained",same.includes("have old := eight_low_return_from_ports L W P a r u v q h p g system ports")&&same.includes("⟨old.1, old.2.1, old.2.2, mixedFull, mixedReturn, ?_⟩"));
 add("room_derived_inside",same.includes("have lower := system.1")&&same.includes("have width := system.2.1")&&same.includes("have room : 8 < W := by omega"));
 add("same_coupled_context",same.includes("have ctx := system.2.2.1"));
 add("complete_ports_unpacked",same.includes("gexpr, gcap, ql8, qb7, hl8, pl8, exited"));
 add("nine_exit_taken_from_existing_coupled_exit",same.includes("⟨exited.1.1, qSeven', selected.2, ql8, qb7, hl8, pl8, gexpr⟩"));
 add("same_uniform_mixed_theorem_call",same.includes("exact mixed_low_following_return W P q h p g 7 ctx room (mixedState selected)"));
 add("no_mixed_column_arithmetic_copy",!same.includes("nextColumns")&&!same.includes("carry_update")&&!same.includes("nlinarith"));
 add("same_return_supplied",same.includes("exact following.2.2.2.2.2 returnIndex first"));
 add("old_exit_before_and_same_return_reused",same.includes("old.2.2.2.2.2 k returnIndex hk exited before first"));
 add("same_post_return_retained",same.includes("simpa only [four] using previous.2.1"));
 const data=by(ds,"EightAllLowReturnData").body;
 add("entire_zero_three_predicate_first",data.startsWith("EightLowReturnData W P q h p g ∧"));
 add("mixed_return_equivalence",data.includes("(returnIndex = 8 ↔ 10 ≤ g 8)"));
 add("mixed_one_delay_exact",data.includes("(g 7 = 1 → (returnIndex ≠ 8 ↔ g 8 = 0))"));
 add("mixed_two_delay_exact",data.includes("g 8 = 1 ∨ g 8 = 2 ∨ g 8 = 7 ∨ g 8 = 8 ∨ g 8 = 9"));
 const pa=by(old,"TenEightResidualReturnPhaseAt"),pe=by(old,"ActualTenEightResidualReturnHistory");
 const na=by(ds,"TenEightAllLowReturnPhaseAt"),ne=by(ds,"ActualTenEightAllLowReturnHistory");
 add("pointwise_whole_parent_first",na.body.startsWith("TenEightResidualReturnPhaseAt t W P w d p g ∧"));
 add("pointwise_parent_body_literal",na.body.includes(pa.body));
 add("endpoint_whole_parent_first",ne.body.startsWith("ActualTenEightResidualReturnHistory t P d p g ∧"));
 add("endpoint_parent_body_literal",ne.body.includes(pe.body));
 const fields=Function(I.flat_fields+"; return fields;")();
 add("pointwise_parent_89_fields",fields(pa.body).length===89,fields(pa.body).length);
 add("endpoint_parent_37_fields",fields(pe.body).length===37,fields(pe.body).length);
 add("pointwise_successor_91_fields",fields(na.body).length===91,fields(na.body).length);
 add("endpoint_successor_39_fields",fields(ne.body).length===39,fields(ne.body).length);
 const enrich=by(ds,"enrich_same_ten_eight_all_low_return"),end=by(ds,"retain_same_ten_eight_all_low_return");
 add("pointwise_8_inputs",enrich.arity===8);
 add("original_9_inputs_literal",end.arity===9&&end.binders===by(old,"retain_same_ten_eight_residual_return").binders);
 add("original_parent_called_once",(end.body.match(/\bretain_same_ten_eight_residual_return\b/g)||[]).length===1);
 add("original_same_witness",end.body.includes("enrich_same_ten_eight_all_low_return t W P w d p g (returns q10)"));
 add("same_ancestor_input_chain",enrich.body.includes("(columnSum a L) (columnSum r M) (columnSum u U)\n      (columnSum v V) (columnSum w W) (columnSum d P) p g"));
 add("new_actual_guard_exact",enrich.body.includes("intro q8 u15 q68")&&enrich.body.includes("have system := (eight q8).1")&&enrich.body.includes("have selected := residual q8 u15 q68"));
 add("no_new_proof_holes",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(I.source));
 add("no_new_clock_or_canonical_input",!end.binders.includes("Canonical")&&!enrich.binders.includes("Canonical")&&end.binders.includes("(ht : 110 ≤ t)"));
 return {schema:"p196.q6-eight.index-seven-all-low.executed-checks.v1",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,failed:checks.filter(x=>!x.pass),scope:"Executed cloud JS text/API/inverse comparisons only. No Lean/parser/native/provider/ref execution."};
};