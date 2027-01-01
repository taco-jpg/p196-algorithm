function checkProfile30Final(apiInputs,deliveryInputs,H) {
 const apiCheck=(function checkProfile30API(I,H){
 const checks=[];const ck=(label,ok)=>checks.push({label,ok:!!ok});const eq=(label,a,b)=>ck(label,H.equal(a,b));const pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 const A=JSON.parse(I.api.raw),B=JSON.parse(I.prior_api.raw),T=JSON.parse(I.types.raw),R=JSON.parse(I.readiness.raw),G=JSON.parse(I.target.raw),V=JSON.parse(I.inverse.raw);
 for(const k of ["api","readiness","target"])eq("exact text "+k,H.textPin(I[k].raw),pin(I[k].pin));
 eq("source pin",A.subject.source,pin(I.source.pin));eq("driver pin",A.subject.driver,pin(I.driver.pin));eq("source complete",A.full_source_utf8,I.source.raw);eq("driver complete",A.full_driver_utf8,I.driver.raw);
 eq("native pending",A.status,"COMPLETE_SOURCE_TYPES_AND_DRIVER_FRESH_MEASURED_RANK_REPAIR_NATIVE_PENDING");
 eq("15 complete declarations",A.complete_declarations.length,15);
 for(const [j,d]of A.complete_declarations.entries()){
  const old=B.complete_declarations[j];
  eq("full declaration slice "+d.name,I.source.raw.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
  eq("current declaration digest "+d.name,H.textPin(d.full_declaration),d.declaration_identity);
  eq("current declaration source "+d.name,d.source,pin(I.source.pin));
  eq("literal header "+d.name,d.full_header,old.full_header);
  eq("literal complete type "+d.name,d.full_type,old.full_type);
  eq("exact sole body change "+d.name,d.full_declaration,old.full_declaration.replace(V.regions[0].before,V.regions[0].after));
 }
 eq("all current complete type rows",A.public_types,T.public_types);eq("nine full types",A.public_types.length,9);
 for(const k of ["ordered_source_audits","ordered_driver_audits","ordered_qualified_audits","source_audit_commands"])eq("unchanged "+k,A[k],B[k]);
 eq("full types packet",A.full_public_type_packet,pin(I.types.pin));eq("current closure",A.current_closure,pin(I.closure.pin));eq("whole inverse",A.whole_inverse,pin(I.inverse.pin));eq("inherited supplier contracts",A.defining_contracts,pin(I.contracts.pin));
 eq("changed declarations",A.changed_declarations,["original_successor_rank"]);eq("one changed body",A.counts.changed_bodies,1);eq("14 unchanged bodies",A.counts.unchanged_other_declarations,14);
 eq("exact original failed source",A.original_failure.source,pin(I.before_source.pin));eq("exact original stdout",A.original_failure.stdout,pin(I.stdout.pin));eq("exact original receipt",A.original_failure.receipt,pin(I.receipt.pin));
 eq("original reject",A.original_failure.source_status,"REJECTED");eq("original driver not entered",A.original_failure.imported_type_status,"NOT_ENTERED");eq("no original adoptable object",A.original_failure.object_adoptable,false);
 eq("original source partition",A.original_failure.reported_partition,{entered:1,rejected:1,uninvoked:13,type_entries:0,new_admissions:0});
 eq("unchanged driver reference",A.inherited_authority.historical_complete_driver_packet,B.inherited_authority.historical_complete_driver_packet);
 eq("prior full peer bound",A.inherited_authority.prior_whole_source_peer,pin(I.prior_peer.pin));eq("prior complete API bound",A.inherited_authority.prior_current_API,pin(I.prior_api.pin));
 for(const [k,j]of [["source","source"],["driver","driver"],["API","api"],["inverse","inverse"],["public_types","types"],["closure","closure"]])eq("readiness "+k,R[k],pin(I[j].pin));
 eq("readiness exact rejected source",R.exact_consumed_source,pin(I.before_source.pin));eq("readiness counts",R.counts,A.counts);eq("readiness literal source audit commands",R.ordered_source_audit_commands,A.source_audit_commands);eq("readiness exact qualified audits",R.ordered_qualified_audits,A.ordered_qualified_audits);
 eq("target source",G.source,pin(I.source.pin));eq("target API",G.author_api,pin(I.api.pin));eq("target driver",G.public_type_audit.source,pin(I.driver.pin));eq("target inverse",G.whole_source_inverse,pin(I.inverse.pin));eq("target readiness",G.readiness,pin(I.readiness.pin));
 eq("target nine full types",G.public_type_count,9);eq("target imported nine types",G.public_type_audit.public_type_count,9);eq("target driver audits",G.public_type_audit.audits,A.ordered_qualified_audits);
 eq("target qualified source audits",G.ordered_audits,A.ordered_qualified_audits);eq("target literal source commands",G.literal_source_audit_commands,A.source_audit_commands);
 eq("unchanged other13 source or driver count",G.current_other13_subject_source_or_driver_changes,0);eq("target rejected source",G.prior_current_source,pin(I.before_source.pin));eq("target source binding",G.source_authority_binding,R.source_binding);
 eq("API source locator",R.source_binding.api_source_path,["subject","source"]);eq("API driver locator",R.source_binding.api_driver_path,["subject","driver"]);
 return {schema:"P196_PROFILE_SUCCESSOR_GUARD30_PEER_API_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.ok),checks};
});
 const deliveryCheck=(function checkProfile30Delivery(I,H){
 const checks=[];const ck=(label,ok)=>checks.push({label,ok:!!ok});const eq=(label,a,b)=>ck(label,H.equal(a,b));const pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 const A=JSON.parse(I.api.raw),N=JSON.parse(I.index.raw),M=JSON.parse(I.map.raw),P=JSON.parse(I.append.raw),F=JSON.parse(I.handoff.raw),C=JSON.parse(I.author_checks.raw);
 const es=[...M.entries,...P.entries];eq("17 complete placements",es.length,17);eq("unique paths",new Set(es.map(e=>e.path)).size,17);eq("append parent",P.base_map,pin(I.map.pin));
 for(const e of es){const w=I.members[e.sha];eq("full readback "+e.path,H.textPin(w.raw),{git_blob:e.sha,bytes:e.bytes,sha256:e.sha256});ck("research-only path "+e.path,e.path.startsWith("research/checkpoints/494839-original-profile-successor-guard30/")&&!e.path.includes("ACTIVATE"));}
 eq("INDEX source",N.subject.source,A.subject.source);eq("INDEX driver",N.subject.driver,A.subject.driver);eq("INDEX API",N.API,pin(I.api.pin));eq("INDEX counts",N.counts,A.counts);
 for(const [k,j]of [["index","index"],["API","api"],["map","map"],["readiness","readiness"],["target","target"],["source","source"],["driver","driver"],["source_inverse","inverse"]])eq("HANDOFF "+k,F[k],pin(I[j].pin));
 eq("author static comparisons",C.comparisons,336);eq("author no findings",C.findings,[]);eq("author result bound by API",A.static.checks,pin(I.author_checks.pin));
 eq("handoff no source execution",F.source_or_driver_exec_count,0);eq("handoff no original endpoint access",F.original_endpoint_requests,0);
 return {schema:"P196_PROFILE_SUCCESSOR_GUARD30_PEER_DELIVERY_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.ok),checks};
});
 const a=apiCheck(apiInputs,H), d=deliveryCheck(deliveryInputs,H);
 return {schema:"P196_PROFILE_SUCCESSOR_GUARD30_PEER_FINAL_CHECKS_V1",comparisons:a.comparisons+d.comparisons,findings:[...a.findings,...d.findings],checks:[...a.checks,...d.checks]};
}
