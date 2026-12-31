function reviewConsolidatedEarlierProvenance(I){
 const H=(0,eval)(I.hash_code+"\n({fingerprint})");
 const out=[];const add=(name,ok,details={})=>out.push({name,status:ok?"PASS":"FAIL",...details});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinEqual=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob_sha1===b.git_blob_sha1;
 const B=n=>I.origins[n].body;
 for(const n of ["constituent_map","current_type_inputs","a0_corrected_audit","a1_audit","a0_original_bad_audit","old_exact_peer","old_parent_prelean_failure"]){
  const p=H.fingerprint(B(n));add("late_whole_origin_"+n,pinEqual(p,I.origins[n].pin),{pin:p});
 }
 const map=JSON.parse(B("constituent_map"));
 add("map_current_source",pinEqual(map.current_source,I.origins.consolidated_source.pin));
 add("map_current_audit",pinEqual(map.current_full_audit,I.origins.consolidated_audit.pin));
 add("map_LF_separator",map.join_separator==="\n"&&map.preseal_separator_annotation_correction.source_audit_unchanged===true);
 function apply(raw,groups,inverse){
  let s=raw;
  for(const g of inverse?groups.slice().reverse():groups){
   const before=inverse?g.after:g.before,after=inverse?g.before:g.after;
   if(s.slice(g.start_utf16,g.start_utf16+before.length)!==before)throw Error("Bad span "+g.label);
   s=s.slice(0,g.start_utf16)+after+s.slice(g.start_utf16+before.length);
  }
  return s;
 }
 let totals={source:0,audit:0};
 for(const [kind,key,which]of [["source","source_constituents",["old_exact","a1_source","a0_source"]],["audit","audit_constituents",["old_exact_audit","a1_audit","a0_corrected_audit"]]]){
  const pieces=[];
  for(let i=0;i<which.length;i++){
   const row=map[key][i],raw=B(which[i]),fresh=apply(raw,row.normalization_groups,false),back=apply(fresh,row.normalization_groups,true),p=H.fingerprint(fresh),target=kind==="source"?B("consolidated_source"):B("consolidated_audit");
   totals[kind]+=row.normalization_groups.length;
   add(kind+"_original_"+row.id,pinEqual(H.fingerprint(raw),row.original));
   add(kind+"_complete_forward_inverse_"+row.id,back===raw&&target.slice(row.start_utf16,row.start_utf16+fresh.length)===fresh&&pinEqual(p,row.normalized_slice_computed_pin));
   add(kind+"_byte_offset_"+row.id,H.fingerprint(target.slice(0,row.start_utf16)).bytes===row.start_utf8_byte);
   pieces.push(fresh);
  }
  add(kind+"_complete_concatenation",pieces.join("\n")===B(kind==="source"?"consolidated_source":"consolidated_audit"));
 }
 add("sixteen_source_and_sixteen_audit_normalizations",totals.source===16&&totals.audit===16);
 const cor=map.a0_literal_correction;
 add("a0_original_and_corrected_pins",pinEqual(cor.original,I.origins.a0_original_bad_audit.pin)&&pinEqual(cor.current,I.origins.a0_corrected_audit.pin));
 add("a0_four_corrections_forward_inverse",cor.groups.length===4&&apply(B("a0_original_bad_audit"),cor.groups,false)===B("a0_corrected_audit")&&apply(B("a0_corrected_audit"),cor.groups,true)===B("a0_original_bad_audit"));
 add("a0_original_uncompiled_status",cor.original_status==="INVALID_EXPLICIT_LITERAL_APPLICATIONS_FOUND_BY_STATIC_REVIEW_UNCOMPILED"&&cor.mathematical_source_changed===false);
 const types=JSON.parse(B("current_type_inputs"));
 add("type_map_current_source_and_audit",pinEqual(types.source,I.origins.consolidated_source.pin)&&pinEqual(types.audit,I.origins.consolidated_audit.pin));
 add("type_map_reader_and_list_adapter",types.reader===I.reader_code&&types.list_adapter===I.list_adapter_code);
 add("type_map_Canonical_exact",same(types.definitions.Canonical.params,I.canonical_template.params)&&same(types.definitions.Canonical.ast,I.canonical_template.ast));
 add("type_map_all_seven_interfaces",types.endpoints.length===7&&types.endpoints.every((x,i)=>x.name===I.public_contracts[i].name&&x.arity===I.public_contracts[i].arity&&x.literal_arity===x.arity)&&types.full_literals===7);
 add("type_map_eighteen_Canonical_expansions",types.total_expanded_Canonical_occurrences===18&&same(types.endpoints.map(x=>x.canonical_expansions),[1,3,3,6,1,1,3]));
 const peer=JSON.parse(B("old_exact_peer"));
 add("retained_old_source_peer_exact_source",pinEqual(peer.source,I.origins.old_exact.pin)&&pinEqual(peer.full_literal_audit,I.origins.old_exact_audit.pin));
 add("retained_old_source_peer_is_not_native_admission",peer.status==="PASS_GENUINE_CURRENT_SOURCE_AND_COMPLETE_LITERAL_NATIVE_PENDING");
 const fail=JSON.parse(B("old_parent_prelean_failure"));
 add("old_prelean_failure_exact_source",pinEqual(fail.source,I.origins.old_exact.pin)&&pinEqual(fail.full_literal_audit,I.origins.old_exact_audit.pin));
 add("old_prelean_failure_not_math_failure",fail.status==="FAILED_SELECTED_PROVIDER_TRANSPORT_BEFORE_LEAN_ZERO_ADMISSION"&&fail.known_leaf_execution_started===false&&fail.no_mathematical_admission===true);
 add("old_consumed_claim_unknown_cost_retained",fail.permanent_source_claim_spent===true&&fail.whole_control_seconds===null&&fail.automatic_retry_or_refund===false);
 return{schema:"P196_CONSOLIDATED_EARLIER_HEAD_INDEPENDENT_PROVENANCE_JOINS_V1",comparisons:out,counts:totals,source_revision:0,prior_141_repeated:0,finite_tables_executed:0,author_suite_replayed:0};
}