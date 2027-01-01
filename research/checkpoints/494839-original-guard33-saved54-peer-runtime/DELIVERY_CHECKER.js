function joinSaved54(S,H){
 const out=[],can=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v),eq=(n,a,b)=>out.push({name:n,pass:can(a)===can(b)});
 const a=S.api.data,x=S.interface.data,d=S.descriptor.data,physical=S.physical.data;
 eq("API subject",a.subject,{helper:S.helper.pin,descriptor:S.descriptor.pin,interface:S.interface.pin});
 eq("API whole helper",a.complete_helper_utf8,S.helper.raw);eq("API whole descriptor",a.complete_descriptor,d);eq("API whole interface",a.interface_full,x);eq("whole inverse",a.whole_inverse,S.inverse.pin);
 eq("API authorities",a.current_original_authority,d.authorities);eq("API current953",a.current953_consumption,S.context.pin);eq("physical pin",a.physical_readback,S.physical.pin);eq("source regions",a.source_regions,62);
 eq("API scope",a.scope,{prior_objects:50,original_indices:[0,1,2,15],copied_indices:[50,51,52,53],counts:d.counts,original_partition:{admitted:4,rejected:2,consumed:6,uninvoked_unconsumed:11},prior38_omissions:"UNCHANGED"});
 const retention=d.providers.map(p=>({path:p.retained_path,pin:p.object}));
 eq("entry",x.entry,"restore_adopted_guard32(m, imports, ready, restored)");
 eq("before",x.before,{providers:50,object_bytes:35332896});eq("after",x.after,{providers:54,object_bytes:37465576});
 eq("four manifest bindings",x.manifest_bindings,{adopted_guard32_helper:S.helper.pin,adopted_guard32_descriptor:S.descriptor.pin,adopted_guard32_retention:retention,guard32_consumption_snapshot:d.authorities});
 const copies=d.providers.map(p=>({index:p.index,module:p.module,source:p.source,object:p.object,imports:p.imports,kind:p.kind,status:"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",original_qualification_locator:{document:p.qualification.document,path:p.qualification.path},original_qualification_digest:p.qualification.whole_row_digest,original_qualification_scope_unchanged:true,original_public_types:p.public_type_count,original_ordered_audits:p.ordered_audits,original_driver:p.driver,original_qualified_receipt:p.evidence.qualified_receipt,retained_and_fully_emitted:{path:p.retained_path,pin:p.object},new_full_public_type_credit:0,source_compiler_invocations:0,provider_compiler_invocations:0,imported_type_audit_invocations:0,new_external_archive_acquisitions:0,original_endpoint_requests:0,old_archive_downloads:0,historical_registry_or_ledger_writes:0}));
 eq("whole expected copy result",x.result,{path:"RESTORED_ADOPTED_GUARD32.json",schema:"P196_GUARD33_ADOPTED_GUARD32_COPY_RESULT_V1",expected:{schema:"P196_GUARD33_ADOPTED_GUARD32_COPY_RESULT_V1",status:"COMPLETE_EXACT_COPY_ONLY",descriptor:S.descriptor.pin,original_adoption:d.authorities.adoption,copies,retained_and_fully_emitted:retention,counts:d.counts,original_qualification_scope_unchanged:true,new_source_provider_or_type_invocations:0,new_external_archive_acquisitions:0}});

 eq("all output locations",x.output_carriers,{common_evidence_root:"adopted_guard32_evidence",individual_evidence_roots:[0,1,2,15].map(j=>"adopted_guard32_evidence/source_"+j),restore_receipts:[50,51,52,53].map(j=>"restored_"+j+"/RESTORE_RECEIPT.json"),fully_emitted_objects:retention,omission_scope:"UNCHANGED_PRIOR38_ONLY"});
 eq("index subject",S.index.data.subject,a.subject);eq("index API",S.index.data.api,S.api.pin);eq("index inverse",S.index.data.whole_inverse,S.inverse.pin);
 eq("physical status",physical.status,"ALL_PATHS_AND_EIGHT_NEW_BINARY_PAYLOADS_MATCH");eq("physical binaries",physical.new_binary_payloads.length,8);eq("physical bytes",physical.new_binary_bytes,2202496);
 for(const p of d.providers)for(const member of p.original_members.filter(z=>z.path.endsWith(".olean"))){
  const actual=physical.new_binary_payloads.find(z=>z.path==="research/checkpoints/494839-original-guard32/original/"+member.path);
  eq("CP613 "+member.path,actual,{path:"research/checkpoints/494839-original-guard32/original/"+member.path,pin:member.pin,status:"EXACT_FULL_BINARY_PATH_READBACK",commit:"e60f7a284fda8b83c4826c79bf9609162ed748bf"});
 }
 const files=[...S.map.data.files,...S.append.data.files];eq("16 paths",files.length,16);eq("16 unique paths",new Set(files.map(z=>z.path)).size,16);eq("map append",S.append.data.base_map,S.map.pin);
 for(const p of files)eq("full delivery "+p.path,H.textPin(S.texts[p.git_blob].raw),{git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 return {schema:"P196_GUARD33_SAVED54_DISTINCT_DELIVERY_CHECKS_V1",comparisons:out.length,findings:out.filter(z=>!z.pass),checks:out,helper_execution:0,original_endpoint_access:0};
}