"use strict";
function run(D,H,S,G,F){
 const checks=[],ck=(name,pass,evidence)=>checks.push({name,pass:!!pass,evidence});
 const rd=S.scan(D.raw),ad=S.scan(D.actual),pc=S.scan(D.parent_raw),pa=S.scan(D.parent_actual),pb=S.scan(D.parent_B),outer=S.scan(D.outer);
 const find=(ds,n)=>{const d=ds.find(x=>x.name===n);if(!d)throw Error(n);return d;};
 const rp=rd.filter(x=>!x.private),ap=ad.filter(x=>!x.private),pub=[...rp,...ap],all=[...rd,...ad];
 const api=JSON.parse(D.api),inv=JSON.parse(D.inverse),fields=JSON.parse(D.field_transport),sup=JSON.parse(D.supply),arg=JSON.parse(D.argument);
 const ownerNames=["TwoFourteenNongrowingPorts","OneSevenFiveGrowingPorts","OneSevenFiveEighteenGrowingHistory","TwoFourteenIncomingHistory","actual_two_fourteen_incoming_history"];
 const owner=outer.filter(d=>ownerNames.includes(d.name));
 for(const[k,v]of Object.entries(D.expected))ck("identity:"+k,JSON.stringify(H.ident(D[k]))===JSON.stringify(v),H.ident(D[k]));
 for(const d of all){
  const item=[...api.public,...api.private].find(x=>x.qualified===d.qualified);
  for(const k of ["header","binders","type","body","declaration"])ck("API:"+d.qualified+":"+k,!!item&&item[k]===d[k]);
  ck("API_arguments:"+d.qualified,!!item&&item.arity===d.arity&&JSON.stringify(item.args)===JSON.stringify(d.args));
 }
 ck("raw_inventory",rp.length===5&&rp.reduce((n,d)=>n+d.arity,0)===62&&rp.filter(d=>d.kind==="def").length===2);
 ck("actual_inventory",ap.length===5&&ap.reduce((n,d)=>n+d.arity,0)===38&&ap.filter(d=>d.kind==="def").length===3);
 ck("declaration_inventory",all.length===44&&all.filter(d=>d.private).length===34);
 ck("imported_inventory",owner.length===5&&owner.reduce((n,d)=>n+d.arity,0)===17&&owner.filter(d=>d.kind==="def").length===4);
 const rm="P196.Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor",am="P196.Direct196Nongrowth.TwoEntryActualTenEightSevenOuterAncestor";
 const imports=s=>[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 ck("raw_import",JSON.stringify(imports(D.raw))===JSON.stringify(["P196.Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor"]));
 ck("actual_imports",JSON.stringify(imports(D.actual))===JSON.stringify([rm,"P196.Direct196Nongrowth.TwoEntryActualTenEightSevenSecondAncestor","P196.Actual196TwoFourteenOuterFirstRows"]));
 ck("raw_public",D.raw_public===G.audit([rm],rp));
 ck("actual_public",D.actual_public===G.audit([am],ap));
 ck("combined_public",D.combined_public===G.audit([rm,am],pub));
 ck("new_imported_audit",D.imported_audit===G.audit(["P196.Actual196TwoFourteenOuterFirstRows"],owner));
 ck("raw_full",D.raw_full==="import "+rm+"\n"+D.parent_full+"\n"+G.section(rp));
 ck("full",D.full==="import "+am+"\n"+D.raw_full+"\n"+G.section(owner)+"\n"+G.section(ap));
 const query=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 const q=query(D.full),pq=query(D.parent_full),nq=query(D.combined_public);
 ck("full_query_count",q.length===275&&new Set(q).size===275,{queries:q.length,unique:new Set(q).size});
 ck("all_260_old_queries_literal",JSON.stringify(q.slice(0,260))===JSON.stringify(pq));
 ck("new_10_queries_literal",nq.length===10&&JSON.stringify(nq)===JSON.stringify(pub.map(d=>d.qualified)));
 ck("new_public_argument_total",pub.reduce((n,d)=>n+d.arity,0)===100);
 ck("full_argument_total",api.counts.full.arguments===2000+100+17);
 ck("full_body_total",api.counts.full.bodies===145+5+4);
 ck("full_example_count",[...D.full.matchAll(/^example\b/gm)].length===275);
 for(const d of [...pub,...owner]){
  const body=G.section([d]);
  ck("full_section:"+d.qualified,D.full.includes(body));
  ck("namespace_before_example:"+d.qualified,body.indexOf("open "+d.namespace+"\n")<body.indexOf("example"));
  if(d.kind==="def")ck("whole_body:"+d.qualified,body.includes("("+d.body+") := by\n  exact Iff.rfl"));
  else ck("all_ordered_arguments:"+d.qualified,body.includes("exact "+d.qualified+" "+d.args.join(" ")));
 }
 for(const[k,source]of [["raw",D.raw],["actual",D.actual]]){
  ck("no_holes:"+k,!/(?:\bsorry\b|\badmit\b|\bnative_decide\b|^axiom\s|^unsafe\s)/m.test(source));
  ck("autoImplicit_false:"+k,source.includes("set_option autoImplicit false\n"));
  ck("async_false:"+k,source.includes("set_option Elab.async false\n"));
  ck("no_extra_width_import:"+k,!/^import .*Width/m.test(source));
 }
 ck("no_FoldedDecimal_carry",!D.full.includes("FoldedDecimal.carry"));
 ck("token_corrected_no_bare_prefix",!(/\bprefix\b/.test(D.raw)));
 const oldRD=S.scan(D.raw_original);
 for(const d of rd){
  const old=find(oldRD,d.name);
  if(["c_pattern_from_b","same_outer_high_phase_impossible"].includes(d.name))
   ck("only_token_delta:"+d.name,d.declaration===old.declaration.replace(/\bprefix\b/g,"bPrefix"));
  else ck("untouched_declaration:"+d.name,d.declaration===old.declaration);
 }
 const token=JSON.parse(D.token_correction);
 ck("token_count",token.spans.length===4);
 let fwd=D.raw_original;
 for(const s of [...token.spans].reverse()){ck("token_original:"+s.start,fwd.slice(s.start,s.start+s.before.length)===s.before);fwd=fwd.slice(0,s.start)+s.after+fwd.slice(s.start+s.before.length);}
 ck("token_forward_whole",fwd===D.raw);
 let back=D.raw;
 for(let i=token.spans.length-1;i>=0;i--){const s=token.spans[i],at=s.start+i;ck("token_selected:"+at,back.slice(at,at+s.after.length)===s.after);back=back.slice(0,at)+s.before+back.slice(at+s.after.length);}
 ck("token_reverse_whole",back===D.raw_original);
 for(const d of inv.audit_token_deltas){
  let a=D[d.key+"_original"];
  for(const s of [...d.spans].reverse()){ck("audit_token_before:"+d.key+":"+s.before_offset,a.slice(s.before_offset,s.before_offset+s.before.length)===s.before);a=a.slice(0,s.before_offset)+s.after+a.slice(s.before_offset+s.before.length);}
  ck("audit_token_forward:"+d.key,a===D[d.key]);
  let b=D[d.key];
  for(const s of [...d.spans].reverse()){ck("audit_token_after:"+d.key+":"+s.after_offset,b.slice(s.after_offset,s.after_offset+s.after.length)===s.after);b=b.slice(0,s.after_offset)+s.before+b.slice(s.after_offset+s.after.length);}
  ck("audit_token_reverse:"+d.key,b===D[d.key+"_original"]);
 }
 ck("historical_prefix_diagnostic",D.prefix_log.includes("unexpected token 'prefix'")&&D.prefix_log.includes(":170:7:"));
 const fn=JSON.parse(D.field_transport);
 const defs=[["pointwise","TenEightSevenSecondPhaseAt","TenEightSevenOuterPhaseAt",95,97],["actual","ActualTenEightSevenSecondHistory","ActualTenEightSevenOuterHistory",43,45]];
 for(const[k,oldName,newName,bn,an]of defs){
  const before=find(pa,oldName),after=find(ad,newName),oldFields=F(before.body),newFields=F(after.body),T=inv.actual_templates[k];
  ck("template:"+k,after.body===T.prefix+before.body+T.suffix);
  ck("counts:"+k,oldFields.length===bn&&newFields.length===an);
  ck("whole_parent_first:"+k,newFields[0].field===oldName+(k==="pointwise"?" t W P w d p g":" t P d p g"));
  ck("all_old_fields:"+k,JSON.stringify(newFields.slice(1,-1))===JSON.stringify(oldFields));
  ck("field_manifest_before:"+k,JSON.stringify(fn[k].before)===JSON.stringify(oldFields));
  ck("field_manifest_after:"+k,JSON.stringify(fn[k].after)===JSON.stringify(newFields));
  ck("field_names_count:"+k,fn[k].names.length===bn);
 }
 const names=xs=>xs.replace(/\s/g,"");
 const point=find(ad,"enrich_same_ten_eight_seven_outer").body,actual=find(ad,"retain_same_ten_eight_seven_outer").body;
 ck("pointwise_destruct_order",names(point).includes("rcaseshistorywith⟨"+fn.pointwise.names.join(",")+"⟩"));
 ck("pointwise_construct_order",names(point).includes("exact⟨retained,"+fn.pointwise.names.join(",")+",outerResult⟩"));
 ck("actual_destruct_order",names(actual).includes("rcasesselectedwith⟨"+fn.actual.names.join(",")+"⟩"));
 ck("actual_construct_order",names(actual).includes("exact⟨parent,"+fn.actual.names.join(",")+",enrich⟩"));
 const oldEnd=find(pa,"retain_same_ten_eight_seven_second"),newEnd=find(ad,"retain_same_ten_eight_seven_outer");
 ck("Original9_binders",newEnd.binders===oldEnd.binders&&newEnd.arity===9);
 ck("Original9_order",JSON.stringify(newEnd.args)===JSON.stringify(oldEnd.args));
 ck("Original9_parent_call",actual.includes("retain_same_ten_eight_seven_second t P d p g ht old fourth start"));
 ck("single_new_raw_call",(point.match(/eight_seven_outer_predecessor/g)||[]).length===1);
 ck("single_actual_supplier",(D.actual.match(/have history := actual_two_fourteen_incoming_history/g)||[]).length===1);
 ck("same_old_C_step",point.includes("t L K H b c room beforeB.2.1 beforeC"));
 ck("same_old_guard",point.includes("(second q8 u15 q68 q77) physical"));
 ck("room_internal",point.includes("have room : 8 < L := system.1"));
 const supplyDecl=find(ad,"EightSevenOuterActualSupply"),supplyFn=find(ad,"supply_same_outer_history").body;
 ck("supply_19_fields",F(supplyDecl.body).length===19);
 ck("full_supplier_record",supplyDecl.body.startsWith("TwoFourteenIncomingHistory (t - 11) H c ∧ H = L ∧"));
 for(const t of ["Canonical (orbit 196 (t - 12)) e I","Canonical (orbit 196 (t - 13)) f J","I = H","J + 1 = I","7 ≤ J","(J = 7 → n = 1)","OneSevenFiveGrowingPorts (columnSum f J) J n","TwoFourteenNongrowingPorts (columnSum e I) I"])ck("actual_supply:"+t,supplyDecl.body.includes(t));
 ck("clock_normalizations",(supplyFn.match(/simpa only \[Nat\.sub_sub\]/g)||[]).length===3);
 ck("same_canonical_C",supplyFn.includes("(t - 11) H c (by omega) canonicalC prefixC"));
 ck("full_source_E_map",supplyDecl.body.includes("∀ i, i < H → nextColumns (columnSum e I) I i = columnSum c H i"));
 ck("full_source_F_map",supplyDecl.body.includes("∀ i, i < I → nextColumns (columnSum f J) J i = columnSum e I i"));
 ck("no_new_previous_columns",!D.actual.includes("previous_columns"));
 const incoming=find(rd,"EightSevenOuterIncoming").body;
 for(const s of ["J + 1 = L","Admissible L e","carry e L = 0","Admissible J f","carry f J = 1","∀ i, i < L → nextColumns e L i = c i","∀ i, i < L → nextColumns f J i = e i","e 0 = 1","e 1 = 7","e 2 = 5","e 3 = 18","f 0 = 10","f 1 = 15","f 2 = 9","f 3 = 8"])ck("physical_input:"+s,incoming.includes(s));
 for(const item of inv.copied_helpers){
  ck("copied_literal:"+item.name,item.before===item.after&&find(rd,item.name).declaration===item.after);
  const donor=item.donor.git_blob===H.ident(D.parent_raw).git_blob?pc:S.scan(D.primitive_growing);
  ck("donor_bound:"+item.name,find(donor,item.name).declaration===item.before);
 }
 const core=find(rd,"same_outer_low_pattern_impossible").body,chain=find(rd,"c_pattern_from_b").body;
 for(const i of [4,5,6,7]){
  ck("true_E_cell:"+i,core.includes("mapped_flat_cell L e c "+i+" ae endE mapE"));
  ck("true_F_cell:"+i,core.includes("mapped_growing_cell J L f e "+i+" width af endF mapF"));
  ck("true_C_cell:"+i,chain.includes("mapped_flat_cell L c b "+i+" ac endC mapC"));
 }
 ck("true_E_third",core.includes("mapped_flat_cell L e c 3 ae endE mapE"));
 ck("true_C_third",chain.includes("mapped_flat_cell L c b 3 ac endC mapC"));
 ck("growing_shifted_outer",find(rd,"actual_growing_cell").type.includes("carry a (L - (i - 1))"));
 ck("f_low4_actual_prefix",core.includes("simp only [carry, f0, f1, f2, f3] <;> decide"));
 ck("f_back3_actual_recurrence",core.includes("folded_carry_transition f J 3")&&core.includes("have bit := cb (J - 4)"));
 ck("epsilon_exhaustive",chain.includes("have cases5 : carry b 5 = 0 ∨ carry b 5 = 1"));
 ck("zero_branch_lower_bounds",core.includes("growing_after_seven")&&core.includes("growing_after_nine"));
 ck("one_branch_correlated_fifth",core.includes("fc5 f4cases"));
 ck("one_branch_correlated_sixth",core.includes("fc6 f5cases"));
 ck("one_branch_upper_bounds",core.includes("growing_after_zero")&&core.includes("growing_after_nine_back_one"));
 ck("old_C_result_retained",find(rd,"EightSevenOuterAncestorData").body.startsWith("EightSevenSecondAncestorData L W P a r u v q h p g b c ∧"));
 ck("exact_final_phase",find(rd,"EightSevenOuterAncestorData").body.endsWith("EightSevenOuterIncoming L J c e f ∧ a 6 = 3 ∧ a 7 = 9"));
 ck("old_low_phase_reused",find(rd,"eight_seven_outer_predecessor").body.includes("old.2.2.2.1 three"));
 for(const d of owner){
  const a=api.used_public.find(x=>x.qualified===d.qualified);
  for(const k of ["header","type","body"])ck("owner_literal:"+d.name+":"+k,a&&a[k]===d[k]);
  ck("owner_identity:"+d.name,a&&a.source.git_blob===H.ident(D.outer).git_blob);
 }
 const originalRecord=JSON.parse(D.outer_original_record);
 ck("original_module_source_join",originalRecord.module==="P196.Actual196TwoFourteenOuterFirstRows"&&originalRecord.source.blob===H.ident(D.outer).git_blob);
 ck("historical_strict_only",originalRecord.status==="STRICT_PASS_ONLY"&&api.verified_supplier_sources.original_record_status.includes("STRICT_PASS_ONLY"));
 ck("Frame_E1_corrob",D.frame.includes("PreviousColumnRow t L d e1 J1 0 ∧ J1 = L"));
 ck("Frame_E2_corrob",D.frame.includes("PreviousColumnRow (t-1) J1 e1 e2 J2 1 ∧ J2+1 = J1"));
 ck("Outer_transitive_import",D.outer.startsWith("import P196.Actual196TwoFourteenOuterAncestry\n"));
 const peer=JSON.parse(D.C_peer_decision),receipt=JSON.parse(D.C_peer_receipt);
 ck("closed_C_peer",peer.verdict==="PASS_SOURCE_API_ONLY_UNCOMPILED"&&peer.independent_checks.passed===1272);
 ck("selected_scope_not_global",arg.remaining.includes("remain open")&&arg.remaining.includes("No global"));
 ck("source_only",api.status==="SOURCE_ONLY_UNCOMPILED"&&sup.status==="SOURCE_ONLY_UNCOMPILED");
 ck("zero_execution",Object.values(api.execution).every(x=>x===0));
 return {schema:"p196.agent295.q7-seven-outer-ancestor.executed-text-api-checks.v1",status:checks.every(x=>x.pass)?"PASS_TEXT_DATA_ONLY":"CHANGES_REQUIRED",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,execution:{JavaScript_text_DATA:true,Lean:0,host:0,native:0,provider:0,finite_enumeration:0}};
}
return {run};