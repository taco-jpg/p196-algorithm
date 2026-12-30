function reviewNative60Intake(F,H) {
 const checks=[],add=(name,ok,detail)=>checks.push({name,ok:!!ok,...(detail===undefined?{}:{detail})});
 const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const verify=(n,r,p)=>{add(n+"_bytes",H.utf8ByteLength(r)===p.bytes);add(n+"_sha256",H.sha256Text(r)===p.sha256);add(n+"_git_format",/^[0-9a-f]{40}$/.test(p.git_blob));};
 for(const[k,v]of Object.entries(F.artifacts)){verify("artifact_"+k,v.raw,v.identity);add("artifact_"+k+"_readback",v.readback===true);}
 for(const[p,v]of Object.entries(F.peers)){verify("peer_"+p,v.raw,v.identity);add("peer_"+p+"_readback",v.readback===true);add("peer_"+p+"_closed",String(v.parsed.status).startsWith("CLOSED"));}
 const A=F.artifacts,I=A.inventory.parsed,S=A.selection.parsed,X=A.sources.parsed,V=A.inverse.parsed,O=A.overlay.parsed,D=A.admission.parsed,IX=A.index.parsed;
 const record=A.record.parsed,registry=A.registry.parsed,ledger=A.ledger.parsed,previous=A.previous_manifest.parsed;
 const subjects=I.subjects,sourceMap=new Map(X.sources.map(x=>[x.module,x])),subjectMap=new Map(subjects.map(x=>[x.module,x]));
 const accepted=new Map(registry.map(x=>[x.module,x])),acceptedSources=new Set(registry.map(x=>x.source.git_blob)),consumed=new Set(ledger.consumed_source_ids);
 const dispositions=new Map(record.dispositions.map(x=>[x.index,x]));
 const projectRows=new Map(I.closure.map(x=>[x.module,x])),sdk=new Set(["Std","Lean"]),peers=F.peers;
 add("whole_selected_subjects",eq(S.subjects,subjects));
 add("counts_consistent",eq(S.counts,I.counts)&&eq(D.counts,I.counts)&&eq(IX.counts,I.counts));
 for(const[k,v]of[["inventory",A.inventory],["selection",A.selection],["source_admission",A.admission],["sources",A.sources],["current_status_overlay",A.overlay],["source_revisions",A.inverse]])add("index_pin_"+k,eq(IX[k],v.identity));
 add("intake_canonical_registry",eq(I.registry,A.registry.identity)&&eq(S.accepted_provider_registry,A.registry.identity)&&eq(O.canonical.registry,A.registry.identity));
 add("intake_canonical_consumption",eq(I.cumulative_consumption,A.ledger.identity)&&eq(S.cumulative_consumption,A.ledger.identity)&&eq(O.canonical.consumption,A.ledger.identity));
 add("intake_original_record",eq(I.previous_original.record,A.record.identity)&&eq(S.prior_native59_record,A.record.identity)&&eq(O.canonical.record,A.record.identity));
 add("current_overlay_exact",eq(I.current_disposition_overlay,A.overlay.identity)&&eq(S.current_disposition_overlay,A.overlay.identity)&&eq(X.current_overlay,A.overlay.identity)&&eq(D.current_disposition_overlay,A.overlay.identity));
 add("selection_candidate_and_authority",eq(S.candidate_inventory,A.inventory.identity)&&eq(S.source_selection_authority,A.admission.identity));
 add("admission_input_pins",eq(D.inventory,A.inventory.identity)&&eq(D.sources,A.sources.identity)&&eq(D.registry,A.registry.identity)&&eq(D.global_consumption,A.ledger.identity)&&eq(D.original59_record,A.record.identity));
 add("source_bundle_count",subjects.length===72&&sourceMap.size===72&&X.sources.length===72&&X.source_count===72);
 add("unique_modules_and_sources",subjectMap.size===72&&new Set(subjects.map(x=>x.source.git_blob)).size===72);
 add("source_only_disabled",S.root_final_control_freeze_required===true&&S.execution_performed===false&&I.execution_performed===false&&X.source_invocations===0&&D.source_invocations===0&&D.compiler_invocations===0&&D.ref_mutations===0);
 add("canonical_registry_size",registry.length===1038&&accepted.size===1038);
 add("canonical_consumption_size",ledger.consumed_source_ids.length===710&&consumed.size===710);
 add("all_original_dispositions_exact",eq(O.original59_source_dispositions,record.dispositions)&&record.dispositions.length===74);
 const originalsUninvoked=record.dispositions.filter(x=>x.classification==="EXPLICIT_UNINVOKED");
 const originalsRejected=record.dispositions.filter(x=>x.classification==="CONSUMED_COMPLETE"&&x.raw_status==="REJECTED");
 add("all49_uninvoked_preserved",eq(I.all_original59_uninvoked,originalsUninvoked)&&originalsUninvoked.length===49);
 const categories={measured_repair:[],unchanged_uninvoked:[],new_math:[]},sourceIds=[],qualifiedAudits=[],graph=[],sdkEdges=[];
 let totalBytes=0,directCohort=0,directAccepted=0,directSdk=0;
 for(let i=0;i<subjects.length;i++){
  const s=subjects[i],b=sourceMap.get(s.module),prefix="subject_"+i;
  add(prefix+"_index",s.index===i);add(prefix+"_path",s.relative_source===s.module.replaceAll(".","/")+".lean");
  add(prefix+"_bundle_identity",!!b&&eq(b.source,s.source)&&b.relative_source===s.relative_source);
  if(!b)continue;
  verify(prefix+"_whole_source",b.full_source,s.source);totalBytes+=H.utf8ByteLength(b.full_source);sourceIds.push(s.source.git_blob);
  const p=H.parseModule(b.full_source),ns=[...b.full_source.matchAll(/^\s*namespace\s+(\S+)\s*$/gm)].map(x=>x[1]);
  const literal=p.audits.map(x=>"#print axioms "+x),full=p.audits.map(x=>ns[0]+"."+x);
  add(prefix+"_single_namespace",ns.length===1);
  add(prefix+"_imports",eq(p.imports,s.imports)&&eq(b.imports,s.imports));
  add(prefix+"_options",eq(p.options.map(x=>"set_option "+x),s.options));
  add(prefix+"_literal_audits",eq(literal,s.literal_ordered_audits));
  add(prefix+"_ordered_qualified_audits",eq(full,s.audits)&&eq(b.audits,s.audits));qualifiedAudits.push(...s.audits);
  add(prefix+"_not_consumed",!consumed.has(s.source.git_blob));
  add(prefix+"_not_accepted_source_or_module",!acceptedSources.has(s.source.git_blob)&&!accepted.has(s.module));
  add(prefix+"_current_overlay",eq(s.current_status_overlay,A.overlay.identity));
  add(prefix+"_admission_row",D.subjects[i].index===i&&D.subjects[i].module===s.module&&eq(D.subjects[i].source,s.source)&&D.subjects[i].partition===s.partition);
  if(categories[s.partition])categories[s.partition].push(i);else add(prefix+"_known_partition",false,s.partition);
  for(let j=0;j<s.imports.length;j++){
   const im=s.imports[j];
   if(sdk.has(im)){directSdk++;add(prefix+"_sdk_"+j,im==="Std"||im==="Lean");continue;}
   const sm=subjectMap.get(im),ap=accepted.get(im);add(prefix+"_import_available_"+j,!!sm||!!ap);
   if(sm){directCohort++;add(prefix+"_topological_"+j,sm.index<i);}else if(ap){directAccepted++;add(prefix+"_accepted_import_"+j,ap.source?.git_blob!==s.source.git_blob);}
  }
  if(s.partition==="unchanged_uninvoked"||s.partition==="measured_repair"){
   const d=dispositions.get(s.original59_index),old=previous.subjects[s.original59_index];
   add(prefix+"_original_record_join",d?.module===s.module&&eq(s.original59_disposition,d));
   add(prefix+"_old_manifest_contract",old?.module===s.module&&eq(s.imports,old.imports)&&eq(s.audits,old.audits)&&s.relative_source===old.relative_source);
   if(s.partition==="unchanged_uninvoked"){
    add(prefix+"_uninvoked_identity",d?.classification==="EXPLICIT_UNINVOKED"&&eq(s.source,d.source)&&eq(s.source,old.source)&&s.status==="ORIGINAL59_EXPLICIT_UNINVOKED_ELIGIBLE");
    add(prefix+"_historical_subject_whole",eq(s.historical_source_metadata,old));
   }else{
    add(prefix+"_rejected_predecessor",d?.raw_status==="REJECTED"&&d?.classification==="CONSUMED_COMPLETE"&&eq(s.original_source,d.source)&&consumed.has(d.source.git_blob)&&s.source.git_blob!==d.source.git_blob&&s.status==="MEASURED_ORIGINAL59_REPAIR_UNINVOKED");
   }
  }else if(s.partition==="new_math"){
   add(prefix+"_new_off_previous",!previous.subjects.some(t=>t.source.git_blob===s.source.git_blob)&&s.status==="NEW_MATHEMATICAL_SOURCE_UNINVOKED");
   const row=O.new_sources.find(x=>x.module===s.module);add(prefix+"_new_overlay",!!row&&eq(row.source,s.source)&&row.group===s.new_pair);
  }
  if(s.partition!=="unchanged_uninvoked"){
   const pp=s.source_review_authority?.independent_peer,peer=pp&&peers[pp.git_blob];
   add(prefix+"_current_closed_peer",!!peer&&eq(peer.identity,pp)&&String(peer.parsed.status).startsWith("CLOSED"));
   const claimed=peer?.parsed.subjects||peer?.parsed.sources||[];
   add(prefix+"_peer_whole_subject",claimed.some(x=>eq(x.source||x,s.source)&&(!x.module||x.module===s.module)));
  }
 }
 add("source_total_bytes",totalBytes===891028&&I.counts.source_bytes===totalBytes);
 add("ordered_audits449",qualifiedAudits.length===449&&I.counts.ordered_audits===qualifiedAudits.length&&X.ordered_audits===449);
 add("partition_counts",categories.measured_repair.length===9&&categories.unchanged_uninvoked.length===49&&categories.new_math.length===14);
 add("partition_positions",eq(I.category_positions.MEASURED_ORIGINAL59_REPAIR_UNINVOKED,categories.measured_repair)&&eq(I.category_positions.ORIGINAL59_EXPLICIT_UNINVOKED_ELIGIBLE,categories.unchanged_uninvoked)&&eq(I.category_positions.NEW_MATHEMATICAL_SOURCE_UNINVOKED,categories.new_math));
 add("all_original59_blocked_selected_exactly",eq(subjects.filter(x=>x.partition==="unchanged_uninvoked").map(x=>x.original59_index).sort((a,b)=>a-b),originalsUninvoked.map(x=>x.index).sort((a,b)=>a-b)));
 add("all_original59_rejected_repaired_exactly",eq(subjects.filter(x=>x.partition==="measured_repair").map(x=>x.original59_index).sort((a,b)=>a-b),originalsRejected.map(x=>x.index).sort((a,b)=>a-b)));
 add("exact_no_original_pass_reentry",!subjects.some(s=>record.dispositions.some(d=>d.raw_status==="PASS"&&d.source.git_blob===s.source.git_blob)));
 add("inverse_nine",V.subjects.length===9&&eq(V.original_record,A.record.identity)&&eq(V.registry,A.registry.identity)&&eq(V.cumulative_consumption,A.ledger.identity));
 const oldTexts=[];
 const cut=(s,start,end)=>Array.from(s).slice(start,end).join("");
 const splice=(s,offset,n,replacement)=>cut(s,0,offset)+replacement+cut(s,offset+n);
 for(const v of V.subjects){
  const s=subjects[v.current_index],b=sourceMap.get(v.module),prefix="inverse_"+v.original_index;
  add(prefix+"_subject",s.module===v.module&&s.original59_index===v.original_index&&eq(s.source,v.successor_source)&&eq(s.original_source,v.original_source));
  const original=dispositions.get(v.original_index);
  add(prefix+"_receipt",eq(v.original_evidence,original.receipt)&&v.original_status==="CONSUMED_REJECTED_ORIGINAL59"&&v.successor_status==="SOURCE_ONLY_UNINVOKED");
  let text=b.full_source;
  for(let j=v.operations.length-1;j>=0;j--){const op=v.operations[j],n=Array.from(op.replacement).length;add(prefix+"_reverse_region_"+j,cut(text,op.offset_chars,op.offset_chars+n)===op.replacement);add(prefix+"_reverse_byte_offset_"+j,H.utf8ByteLength(cut(text,0,op.offset_chars))===op.offset_bytes);text=splice(text,op.offset_chars,n,op.old);}
  verify(prefix+"_restored_original",text,v.original_source);oldTexts.push({module:v.module,source:v.original_source,full_source:text});
  const oldParse=H.parseModule(text),newParse=H.parseModule(b.full_source);
  add(prefix+"_imports_options_audits",eq(oldParse.imports,newParse.imports)&&eq(oldParse.options,newParse.options)&&eq(oldParse.audits,newParse.audits));
  add(prefix+"_whole_contract_records",eq(v.original_contract,v.successor_contract));
  for(let j=0;j<v.operations.length;j++){const op=v.operations[j],n=Array.from(op.old).length;add(prefix+"_forward_region_"+j,cut(text,op.offset_chars,op.offset_chars+n)===op.old);add(prefix+"_forward_byte_offset_"+j,H.utf8ByteLength(cut(text,0,op.offset_chars))===op.offset_bytes);text=splice(text,op.offset_chars,n,op.replacement);}
  add(prefix+"_whole_forward",text===b.full_source);
  const ov=O.proof_only_repair_bindings.find(x=>x.original_index===v.original_index);add(prefix+"_overlay_current",!!ov&&eq(ov.current_source,v.successor_source)&&eq(ov.original_source,v.original_source)&&eq(ov.independent_peer,v.independent_peer));
 }
 add("closure_unique_682",projectRows.size===682&&I.closure.length===682);
 for(const [i,r]of I.closure.entries()){
  const s=subjectMap.get(r.module),p=accepted.get(r.module);
  add("closure_"+i+"_current_source",s?eq(r.source,s.source):!!p&&eq(r.source,p.source));
  add("closure_"+i+"_exact_imports",s?eq(r.imports,s.imports):!!p&&eq(r.imports,p.imports));
  add("closure_"+i+"_exact_status",r.status===(s?"CURRENT_SOURCE_ONLY_UNINVOKED":"ACCEPTED1038_RESTORE_ONLY"));
  add("closure_"+i+"_no_duplicate_imports",new Set(r.imports).size===r.imports.length);
  for(const im of r.imports){if(sdk.has(im))sdkEdges.push({from:r.module,to:im});else{graph.push({from:r.module,to:im});add("edge_"+r.module+"_"+im,projectRows.has(im));}}
 }
 const reachable=new Set(),visiting=new Set(),cycles=[];
 const visit=m=>{if(visiting.has(m)){cycles.push(m);return;}if(reachable.has(m))return;const r=projectRows.get(m);if(!r)return;visiting.add(m);for(const q of r.imports)if(!sdk.has(q))visit(q);visiting.delete(m);reachable.add(m);};
 for(const s of subjects)visit(s.module);
 add("whole_closure_reachable",reachable.size===682&&I.closure.every(x=>reachable.has(x.module)));
 add("whole_closure_acyclic",cycles.length===0);
 const acceptedExternal=I.closure.filter(x=>!subjectMap.has(x.module));
 add("accepted_external610",acceptedExternal.length===610);
 const observedCounts={subjects:72,ordered_audits:qualifiedAudits.length,source_bytes:totalBytes,measured_original59_repairs:categories.measured_repair.length,unchanged_original59_explicit_uninvoked:categories.unchanged_uninvoked.length,new_mathematical_modules:categories.new_math.length,accepted_external_providers:acceptedExternal.length,full_import_closure:projectRows.size,project_import_edges:graph.length,sdk_import_edges:sdkEdges.length,total_import_edges:graph.length+sdkEdges.length,direct_project_import_edges:directCohort+directAccepted,direct_cohort_import_edges:directCohort,direct_accepted_import_edges:directAccepted,direct_sdk_import_edges:directSdk,missing_imports:graph.filter(e=>!projectRows.has(e.to)).length,cycles:cycles.length};
 add("all_counts_derived_exactly",eq(observedCounts,I.counts));
 add("no_unapproved_sdk",sdkEdges.every(e=>sdk.has(e.to)));
 add("all_index_peer_pins_closed",[...IX.independent_repair_peers,...IX.new_source_peers].every(p=>peers[p.git_blob]&&eq(peers[p.git_blob].identity,p)));
 add("overlay_retains_historical_qualification",O.qualification.includes("historical")&&O.execution_count===0);
 return{schema:"P196_NATIVE60_SOURCE_INTAKE_INDEPENDENT_STATIC_CHECKS_V1",qualification:"Exact immutable source text, identities, original dispositions, closed-peer bindings, inverse text regions and import graph only. No Lean source, provider, classifier, controller or author checker executed; closed mathematical reviews were not repeated.",checks,summary:{checks:checks.length,findings:checks.filter(x=>!x.ok).length,...observedCounts},findings:checks.filter(x=>!x.ok),graph:{project_edges:graph,sdk_edges:sdkEdges},restored_original_source_pins:oldTexts.map(x=>({module:x.module,source:x.source}))};
}