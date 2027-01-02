function checkNative48SupplierPeer(J,I,H){
 const checks=[],eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)}),ok=(name,b)=>checks.push({name,pass:!!b});
 const W=J.documents,P=k=>JSON.parse(W[k].raw),A=P("primary"),Q=P("qualification"),B=P("parent_interfaces"),T=P("target_bindings"),R=P("author_checks"),M=P("parts"),AP=P("authority_peer");
 for(const[k,w]of Object.entries(W))eq("whole."+k,H.textPin(w.raw),w.pin);
 for(const[k,j]of [["qualification","qualification"],["parent_bindings","parent_interfaces"],["target_bindings","target_bindings"],["checker","checker"],["input_parts","parts"],["input_map","input_map"],["checks","author_checks"]])eq("primary."+k,A[k],W[j].pin);
 eq("input.whole",A.input,M.whole);eq("input.parts_only",A.whole_input_blob_saved,false);eq("input.parts_count",M.parts.length,12);
 eq("author.comparisons",R.comparisons,3391);eq("author.findings",R.findings,[]);
 eq("author.parent_identity",R.parent_bindings,W.parent_interfaces.pin);eq("author.target_identity",R.target_bindings,W.target_bindings.pin);
 const base=JSON.parse(W.qualification.raw);delete base.static;delete base.static_linkage;
 eq("qualification.base_identity",H.textPin(JSON.stringify(base,null,2)+"\n"),R.qualification_base);
 eq("qualification.static",Q.static.checks,W.author_checks.pin);eq("qualification.parts",Q.static.input_parts,W.parts.pin);
 eq("qualification.parent",Q.repaired_parent_interfaces,W.parent_interfaces.pin);
 eq("qualification.linked_parent",Q.static_linkage.parent_bindings,W.parent_interfaces.pin);
 eq("qualification.linked_targets",Q.static_linkage.target_bindings,W.target_bindings.pin);
 const auth=Object.fromEntries(Object.entries(I.authority).map(([k,w])=>[k.toLowerCase(),w.pin]));
 for(const [name,obj]of [["qualification",Q],["parent",B],["target",T]])eq("authority."+name,obj.authority,auth);
 eq("authority.provider_pin",auth.providers.git_blob,"1a48a0d4651e4b3e0bfe5e5f832c462839f112ae");
 eq("authority.ledger_pin",auth.current.git_blob,"92b8207df04ecebcdb76162b21f6ea06bb3efe41");
 eq("authority.ratification_pin",auth.ratification.git_blob,"f5671515130b47ad2b98ce4219812b7a290f8832");
 eq("authority.retained_peer_count",AP.comparisons,843);eq("authority.retained_peer_findings",AP.findings,[]);
 eq("target.projection",Q.targets,T.targets);eq("target.counts",Q.counts,T.counts);eq("target.primary_counts",A.counts,Q.counts);
 eq("target.fixed_selectors",T.exact_current_target_selectors,I.exact_selectors.pin);
 eq("target.root_selection",T.root_selection,I.root_selection.pin);
 const X=JSON.parse(I.exact_selectors.raw),owners=Object.fromEntries(I.owner_sources.map(w=>[w.module,w])),ps=JSON.parse(I.authority.PROVIDERS.raw).providers;
 const deps=[[],[0],[1],[],[3],[1,4],[],[6],[3,7]];
 for(const t of T.targets){
  const i=t.index,s=I.subjects[i],a=JSON.parse(s.API.raw),p=JSON.parse(s.peer.raw),x=X.build_order[i];
  for(const k of ["source","driver","API","peer","closure"])eq("target."+i+"."+k,t[k],s[k].pin);
  eq("target."+i+".types",t.complete_public_types,a.public_types);
  eq("target."+i+".type_count",t.public_type_count,x.public_type_audit.public_type_count);
  eq("target."+i+".audits",t.ordered_audits,x.audits);
  eq("target."+i+".peer_status",t.peer_status,p.status);eq("target."+i+".findings",p.findings,[]);
  eq("target."+i+".unchanged",Q.subjects[i].primary_API_and_closure_unchanged,true);
  eq("target."+i+".pending",t.direct_dependencies.filter(d=>d.status==="SELECTED_FRESH_NATIVE48_PENDING").map(d=>d.selected_index).sort((a,b)=>a-b),deps[i]);
  eq("target."+i+".uninvoked",t.native_status,"UNINVOKED");
 }
 eq("selection.totals",[T.targets.length,T.counts.source_bytes,T.counts.driver_bytes,T.counts.full_public_types,T.counts.ordered_audits],[9,51733,11131,18,16]);
 eq("closure.counts",[Q.qualified_suppliers.length,Q.selected_pending_suppliers.length],[55,9]);
 eq("support.FourColumn",T.targets[6].public_type_count-T.targets[6].ordered_audits.length,2);
 for(const i of [6,7,8])eq("four.literal_token."+i,T.targets[i].peer_status,"COMPLETE_STATIC_SOURCE_TYPE_API_REVIEW_PENDING_EFFECTIVE_PARENT_JOIN_AND_NATIVE");
 eq("contract.counts",[B.contracts.length,B.rebound_contracts.length,B.counts.headers_literal,B.counts.whole_bodies_literal,B.counts.reviewed_changed_bodies],[126,7,126,124,2]);
 const at=(o,p)=>p.reduce((x,k)=>x[k],o);
 for(const r of B.contracts){
  const a=JSON.parse(I.subjects[r.consumer_index].API.raw),path=B.contract_paths.find(p=>p.selected_index===r.consumer_index).path,h=at(a,path)[r.contract_index],c=r.current_contract,o=owners[r.current_owner.module];
  ok("contract.full_current_join."+r.consumer_index+"."+r.contract_index,H.equal(r.historical_contract,h)&&c.full_header===h.full_header&&o.raw.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration&&r.body_literal===(c.full_declaration===h.full_declaration));
 }
 const changed=B.contracts.filter(r=>!r.body_literal);
 eq("contract.changed_names",changed.map(r=>r.qualified_name),["P196.OriginalMotifReturnedScalarBoundary.returned_scalar_core_legal_calendar_with_growth","P196.OriginalMotifInfiniteScalarCoreReturn.infinite_scalar_core_return"]);
 eq("contract.selected_repair_status",changed[0].current_owner.status,"SELECTED_FRESH_NATIVE48_PENDING");
 eq("contract.accepted_repair_status",changed[1].current_owner.status,"QUALIFIED_ACTUAL233");
 eq("contract.accepted_repair_object",changed[1].current_owner.object,ps[230].object);
 const expected=[["returned_scalar_core_legal_calendar_with_growth",false,0],["middle_ge",true,3]];
 eq("repair.count",B.repair_interfaces.length,2);
 B.repair_interfaces.forEach((ri,i)=>{
  const r=ri.rows.filter(x=>!x.whole_declaration_literal),s=I.subjects[expected[i][2]],v=JSON.parse(I.repair_documents[i].raw);
  eq("repair."+i+".complete_source",H.textPin(v.full_after_utf8),s.source.pin);
  eq("repair."+i+".current_API",ri.current_API,s.API.pin);eq("repair."+i+".current_peer",ri.current_full_peer,s.peer.pin);
  eq("repair."+i+".all_headers",ri.all_headers_literal,true);eq("repair."+i+".one_body",r.length,1);
  eq("repair."+i+".exact_row",[r[0].name,r[0].before.private,r[0].after.private],[expected[i][0],expected[i][1],expected[i][1]]);
  eq("repair."+i+".header",r[0].after.full_header,r[0].before.full_header);
  eq("repair."+i+".full_body",s.source.raw.slice(r[0].after.source_start_utf16,r[0].after.source_end_utf16),r[0].after.full_declaration);
  eq("repair."+i+".one_region",v.regions.length,1);
  let before=v.full_after_utf8;for(const d of [...v.regions].reverse()){eq("repair."+i+".inverse_slice",before.slice(d.old_start_utf16,d.old_start_utf16+d.new_text.length),d.new_text);before=before.slice(0,d.old_start_utf16)+d.old_text+before.slice(d.old_start_utf16+d.new_text.length);}
  eq("repair."+i+".complete_reverse",before,v.full_before_utf8);
 });
 eq("retained47.parent",B.retained_native47_parent_interfaces,I.prior_parent_bindings.pin);
 eq("retained47.peer",B.retained_native47_parent_peer,I.prior_parent_peer.pin);
 eq("retained47.qualification",B.retained_native47_qualification,I.prior_supplier.pin);
 eq("retained47.uninvoked_selected",Q.retained_native47_uninvoked.subjects.map(r=>r.selected_index),[1,2,4,5]);
 eq("retained47.uninvoked_original",Q.retained_native47_uninvoked.subjects.map(r=>r.prior_native47_index),[2,4,7,9]);
 eq("four.overlay",B.retained_fourclock_effective_parent.packet,I.four_overlay.pin);
 eq("four.overlay_peer",B.retained_fourclock_effective_parent.peer,I.four_overlay_peer.pin);
 eq("four.current_Budget_peer_join",B.retained_fourclock_effective_parent.current_parent_peer_join,I.four_budget_peer_join.pin);
 const br=B.contracts.find(r=>r.consumer_index===8&&r.current_owner.module===I.subjects[3].module);
 eq("four.Budget_source",br.current_owner.source,I.subjects[3].source.pin);eq("four.Budget_peer",br.current_owner.peer,I.subjects[3].peer.pin);eq("four.used_public_body_literal",br.body_literal,true);
 for(const k of ["source_changes","driver_changes","API_changes","native_invocations"])eq("parent.zero."+k,B[k],0);
 for(const k of ["source_compiler_invocations","imported_driver_invocations","native_invocations","ref_mutations"])eq("qualification.zero."+k,Q[k],0);
 const findings=checks.filter(c=>!c.pass).map(c=>({check:c.name}));
 return {schema:"P196_FRONTIER_NATIVE48_SUPPLIER_FINAL_JOIN_CHECKS_V1",status:findings.length?"FAIL":"PASS",comparisons:checks.length,findings,checks,execution:{compiler:0,native:0,controller:0,observer:0,adopter:0,original_endpoint:0,ref_mutations:0}};
}
