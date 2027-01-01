async function runGuard24ObserverSyntheticCase(observerSource,planTemplate,planPin,H,build,name){
 const specs={
  all_pass:{options:{},adopt:7,ok:true},
  source0_rejected_blocks_chain:{options:{sourceFail:0},adopt:0,ok:true},
  source5_rejected_blocks_growth:{options:{sourceFail:5},adopt:5,ok:true},
  source2_timeout:{options:{sourceTimeout:2},adopt:2,ok:true},
  type0_rejected_blocks_chain:{options:{typeFail:0},adopt:0,ok:true},
  type5_timeout_held:{options:{typeTimeout:5},adopt:5,ok:true},
  fabricated_empty_block:{options:{emptyUninvoked:0},ok:false,contains:"genuine unavailable import"},
  incomplete_batch:{options:{},incomplete:true},
  missing_start:{options:{},remove:"source_0/PROCESS_STARTED.json",ok:false},
  missing_fresh_source_object:{options:{},remove:planTemplate.targets[0].source_object_path,ok:false},
  missing_fresh_type_object:{options:{},remove:"source_0_public_types/Audit.olean",ok:false},
  missing_retention_inventory:{options:{},remove:"CLOUD_CARRIER_INVENTORY.json",ok:false},
  wrong_original_marker:{options:{},ok:false},
  fresh_payload_omission_attempt:{options:{},ok:false},
  wrong_inventory_acquisition_count:{options:{},ok:false},
  wrong_batch_acquisition_count:{options:{},ok:false},
  fabricated_copy1_result:{options:{},ok:false},
  sorry_axiom_source:{options:{},ok:false,contains:"allowed axioms"},
  changed_imported_driver:{options:{},ok:false},
  wrong_batch_entry_count:{options:{},ok:false},
  dropped_cache_fresh_object:{options:{},ok:false},
  changed_outside_cone_scope:{options:{},ok:false},
  changed_normalize_scope:{options:{},ok:false},
  duplicate_member_path:{options:{},ok:false},
  strict_uint8_reader:{options:{},ok:false},
  consumed_before_popen_abort:{options:{},incomplete:true},
  started_without_outcome_abort:{options:{},incomplete:true}
 };
 const q=specs[name];if(!q)throw Error("Unknown synthetic case "+name);
 const F=build(planTemplate,H,q.options),edit=(path,fn)=>{const v=F.json(path);fn(v);F.put(path,v);};
 if(q.remove)F.del(q.remove);
 if(name==="incomplete_batch")F.del("BATCH_RECEIPT.json");
 if(name==="wrong_original_marker")F.input.omission_markers[0].pin={...F.input.omission_markers[0].pin,sha256:"0".repeat(64)};
 if(name==="fresh_payload_omission_attempt")F.input.omission_markers.push({path:F.plan.targets[0].source_object_path,pin:F.catalogue.get(F.plan.targets[0].source_object_path),artifact_bytes_retained:true,catalogue:F.plan.prior_carrier_catalog,reason:"EXACT_PRIOR_PROVIDER_DUPLICATE"});
 if(name==="wrong_inventory_acquisition_count")edit("CLOUD_CARRIER_INVENTORY.json",v=>v.new_external_archive_acquisitions=1);
 if(name==="wrong_batch_acquisition_count")edit("BATCH_RECEIPT.json",v=>v.new_external_archive_acquisitions=1);
 if(name==="fabricated_copy1_result")edit("FRESH_CACHE_MANIFEST.json",v=>v.copy_only_run_normalize_result={status:"SYNTHETIC_UNAUTHORIZED_CURRENT_COPY"});
 if(name==="sorry_axiom_source")F.put("source_0/STDOUT.txt","'"+F.plan.targets[0].ordered_audits[0]+"' depends on axioms: [sorryAx]\n");
 if(name==="changed_imported_driver")F.put("source_0_public_types/AUDIT.lean.txt","SYNTHETIC_CHANGED_DRIVER\n");
 if(name==="wrong_batch_entry_count")edit("BATCH_RECEIPT.json",v=>v.source_compiler_invocations=6);
 if(name==="dropped_cache_fresh_object")edit("FRESH_CACHE_MANIFEST.json",v=>v.verified_new_guard_objects.pop());
 if(name==="changed_outside_cone_scope")edit("FRESH_CACHE_MANIFEST.json",v=>v.outside_required_cone_qualification="SYNTHETIC_REVOKED");
 if(name==="changed_normalize_scope")edit("restored_37/RESTORE_RECEIPT.json",v=>v.new_full_public_type_credit=6);
 const abort=name==="consumed_before_popen_abort"||name==="started_without_outcome_abort";
 if(abort){
  F.del("BATCH_RECEIPT.json");F.del("FRESH_CACHE_MANIFEST.json");
  const keep=new Set(["source_0/SOURCE_CONSUMED.json","source_0/SOURCE.lean.txt"]);
  if(name==="started_without_outcome_abort")keep.add("source_0/PROCESS_STARTED.json");
  for(const p of Array.from(F.catalogue.keys()))if(/^source_\d+(?:_public_types)?\//.test(p)&&!keep.has(p))F.del(p);
  F.put("CONTROLLER_FAILURE.json",{schema:"P196_ORIGINAL_GUARD_CONTROLLER_FAILURE_V1",automatic_retry_allowed:false,historical_registry_or_ledger_writes:0,message:"SYNTHETIC_CONTROL_ABORT",consumed_sources:["source_0/SOURCE_CONSUMED.json"],process_started:name==="started_without_outcome_abort"?["source_0/PROCESS_STARTED.json"]:[]});
  for(const t of F.plan.targets.slice(1))F.put("source_"+t.index+"/UNINVOKED.json",{module:t.module,source:t.source,role:t.role,status:"EXPLICIT_UNINVOKED",reason:"Controller stopped before this scope-entry consumption marker"});
 }
 F.refresh();
 if(name==="duplicate_member_path")F.input.members.push({...F.input.members[0]});
 const originalPlanPin={git_blob:planPin.git_blob,bytes:planPin.bytes,sha256:planPin.sha256},old=JSON.stringify(originalPlanPin),neu=JSON.stringify(H.textPin(F.planRaw));
 if(observerSource.split(old).length!==2)throw Error("Exactly one fixture-only immutable plan rebind");
 const observe=eval("(()=>{"+observerSource.replace(old,neu)+";return observeOriginalGuard24;})()");
 const reader=name==="strict_uint8_reader"?async(path,size)=>Array.from(await F.readMember(path,size)):F.readMember;
 const report=await observe(F.planRaw,F.input,reader);
 let pass;
 if(q.incomplete)pass=report.status==="INCOMPLETE_ORIGINAL_EVIDENCE_PRESERVE_ONLY"&&report.adoptable_new_sources.length===0&&report.findings.length===0;
 else if(q.ok)pass=report.status==="VERIFIED_ORIGINAL_PARTITION_ADOPTION_CANDIDATES"&&report.findings.length===0&&report.adoptable_new_sources.length===q.adopt;
 else pass=report.adoptable_new_sources.length===0&&report.findings.length>0;
 if(q.contains)pass=pass&&report.findings.some(x=>x.name.includes(q.contains));
 if(name==="type5_timeout_held")pass=pass&&report.individual_dispositions.some(r=>r.index===5&&r.status==="IMPORT_TYPE_AUDIT_REJECTED"&&r.inner_type_status==="TIMEOUT"&&r.held_original_object);
 if(name==="incomplete_batch")pass=pass&&report.source_and_type_verified_candidates.length===7;
 if(abort)pass=pass&&report.consumed_source_identities.length===1&&report.consumed_source_identities[0].index===0&&report.consumed_source_identities[0].reentry_allowed===false&&report.source_and_type_verified_candidates.length===0&&report.individual_dispositions[0].status===(name==="consumed_before_popen_abort"?"CONSUMED_OUTCOME_UNKNOWN":"STARTED_OUTCOME_UNKNOWN")&&report.individual_dispositions.slice(1).every(r=>r.status==="EXPLICIT_UNINVOKED_CONTROL_ABORT");
 if(q.ok)pass=pass&&report.omission_witnesses.length===38&&!F.readLog.some(p=>p.startsWith("COPY_ONLY_RUN_NORMALIZE/"))&&F.readLog.includes("restored_37/RESTORE_RECEIPT.json");
 return{name,pass,status:report.status,comparisons:report.comparisons,findings:report.findings.length,first_findings:report.findings.slice(0,5),adoptable_count:report.adoptable_new_sources.length,preserved_candidates:report.source_and_type_verified_candidates.length,consumed_count:report.consumed_source_identities.length,dispositions:report.individual_dispositions.map(r=>({index:r.index,status:r.status})),fixture_only_plan_constant_rebind:true,actual_evidence_used:false};
}
