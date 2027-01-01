async function runGuard23ObserverSyntheticCase(observerSource,planTemplate,H,build,name){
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
  missing_normalize_object:{options:{},remove:"COPY_ONLY_RUN_NORMALIZE/objects/P196/CarrySwitchRunNormalize.olean",ok:false},
  missing_outer_archive:{options:{},remove:"COPY_ONLY_RUN_NORMALIZE/donor-run-normalize-original-compile.zip",ok:false},
  missing_inner_archive:{options:{},remove:"COPY_ONLY_RUN_NORMALIZE/run-normalize-original-compile.tar.gz",ok:false},
  missing_retention_inventory:{options:{},remove:"CLOUD_CARRIER_INVENTORY.json",ok:false},
  wrong_original_marker:{options:{},ok:false},
  fresh_payload_omission_attempt:{options:{},ok:false},
  wrong_copy_acquisition_count:{options:{},ok:false},
  wrong_artifact_digest:{options:{},ok:false},
  wrong_captured_source:{options:{},ok:false},
  sorry_axiom_source:{options:{},ok:false,contains:"allowed axioms"},
  changed_imported_driver:{options:{},ok:false},
  wrong_batch_entry_count:{options:{},ok:false},
  dropped_cache_fresh_object:{options:{},ok:false},
  changed_outside_cone_scope:{options:{},ok:false},
  changed_prior_restore_scope:{options:{},ok:false},
  unknown_outcome_no_reentry:{options:{},incomplete:true},
  duplicate_member_path:{options:{},ok:false},
  strict_uint8_reader:{options:{},ok:false}
 };
 const q=specs[name];if(!q)throw Error("Unknown synthetic case "+name);
 const F=build(planTemplate,H,q.options),edit=(path,fn)=>{const v=F.json(path);fn(v);F.put(path,v);};
 if(q.remove)F.del(q.remove);
 if(name==="incomplete_batch")F.del("BATCH_RECEIPT.json");
 if(name==="wrong_original_marker")F.input.omission_markers[0].pin={...F.input.omission_markers[0].pin,sha256:"0".repeat(64)};
 if(name==="fresh_payload_omission_attempt")F.input.omission_markers.push({path:F.plan.targets[0].source_object_path,pin:F.catalogue.get(F.plan.targets[0].source_object_path),artifact_bytes_retained:true,catalogue:F.plan.prior_carrier_catalog,reason:"EXACT_PRIOR_PROVIDER_DUPLICATE"});
 if(name==="wrong_copy_acquisition_count")edit("COPY_ONLY_RUN_NORMALIZE/REQUEST_COUNTS.json",v=>v.counts.new_external_archive_acquisitions=2);
 if(name==="wrong_artifact_digest")edit("COPY_ONLY_RUN_NORMALIZE/donors/run-normalize-original-compile.json",v=>v.digest="sha256:"+"0".repeat(64));
 if(name==="wrong_captured_source")edit("COPY_ONLY_RUN_NORMALIZE/original_members/compile_receipt.json",v=>v.exact_source_utf8="SYNTHETIC_CHANGED");
 if(name==="sorry_axiom_source")F.put("source_0/STDOUT.txt","'"+F.plan.targets[0].ordered_audits[0]+"' depends on axioms: [sorryAx]\n");
 if(name==="changed_imported_driver")F.put("source_0_public_types/AUDIT.lean.txt","SYNTHETIC_CHANGED_DRIVER\n");
 if(name==="wrong_batch_entry_count")edit("BATCH_RECEIPT.json",v=>v.source_compiler_invocations=6);
 if(name==="dropped_cache_fresh_object")edit("FRESH_CACHE_MANIFEST.json",v=>v.verified_new_guard_objects.pop());
 if(name==="changed_outside_cone_scope")edit("FRESH_CACHE_MANIFEST.json",v=>v.outside_required_cone_qualification="SYNTHETIC_REVOKED");
 if(name==="changed_prior_restore_scope")edit("restored_0/RESTORE_RECEIPT.json",v=>v.new_full_public_type_credit=1);
 if(name==="unknown_outcome_no_reentry"){
   F.del("BATCH_RECEIPT.json");F.del("source_6/PROCESS_STARTED.json");F.del("source_6/RECEIPT.json");F.del("source_6/QUALIFIED_RECEIPT.json");
 }
 F.refresh();
 if(name==="duplicate_member_path")F.input.members.push({...F.input.members[0]});
 const originalPlanPin={git_blob:planTemplate.__observer_plan_pin.git_blob,bytes:planTemplate.__observer_plan_pin.bytes,sha256:planTemplate.__observer_plan_pin.sha256};
 const old=JSON.stringify(originalPlanPin),neu=JSON.stringify(H.textPin(F.planRaw));
 if(observerSource.split(old).length!==2)throw Error("Exactly one fixture-only immutable plan rebind");
 const evalSource=observerSource.replace(old,neu);
 const observe=eval("(()=>{"+evalSource+";return observeOriginalGuard23;})()");
 const reader=name==="strict_uint8_reader"?async(path,size)=>Array.from(await F.readMember(path,size)):F.readMember;
 const report=await observe(F.planRaw,F.input,reader);
 let pass;
 if(q.incomplete)pass=report.status==="INCOMPLETE_ORIGINAL_EVIDENCE_PRESERVE_ONLY"&&report.adoptable_new_sources.length===0&&report.source_and_type_verified_candidates.length>0;
 else if(q.ok)pass=report.status==="VERIFIED_ORIGINAL_PARTITION_ADOPTION_CANDIDATES"&&report.findings.length===0&&report.adoptable_new_sources.length===q.adopt;
 else pass=report.adoptable_new_sources.length===0&&report.findings.length>0;
 if(q.contains)pass=pass&&report.findings.some(x=>x.name.includes(q.contains));
 if(name==="type5_timeout_held")pass=pass&&report.individual_dispositions.some(r=>r.index===5&&r.status==="IMPORT_TYPE_AUDIT_REJECTED"&&r.inner_type_status==="TIMEOUT"&&r.held_original_object);
 if(name==="unknown_outcome_no_reentry")pass=pass&&report.consumed_source_identities.some(r=>r.index===6&&r.reentry_allowed===false);
 const firstReader=F.readLog.some(p=>p.endsWith("donor-run-normalize-original-compile.zip"))&&F.readLog.some(p=>p.endsWith("run-normalize-original-compile.tar.gz"));
 if(q.ok)pass=pass&&firstReader;
 return{name,pass,status:report.status,comparisons:report.comparisons,findings:report.findings.length,first_findings:report.findings.slice(0,5),adoptable_count:report.adoptable_new_sources.length,preserved_candidates:report.source_and_type_verified_candidates.length,consumed_count:report.consumed_source_identities.length,fixture_only_plan_constant_rebind:true,actual_evidence_used:false};
}

