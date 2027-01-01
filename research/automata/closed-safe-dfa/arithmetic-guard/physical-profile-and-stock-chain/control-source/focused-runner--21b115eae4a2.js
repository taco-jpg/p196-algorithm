async function runGuard28FocusedCase(source,plan,planPin,H,build,name){
 const cases={all_pass:{},fresh_source0_rejected:{sourceFail:0},fresh_type0_rejected:{typeFail:0},mixed_lineage4_rejected:{sourceFail:4},missing_added27_object:{},wrong_added27_restore_scope:{},missing_batch_latest27:{},omitted_added27_object:{},missing_original27_qualification:{},source_consumed_controller_abort:{}};
 if(!(name in cases))throw Error("Unknown focused case");
 const F=build(plan,H,cases[name]),ap=F.plan.adopted_guard27,edit=(path,f)=>{const v=F.json(path);f(v);F.put(path,v);};
 if(name==="missing_added27_object")F.del(ap.retained.path);
 if(name==="wrong_added27_restore_scope")edit(ap.restore_receipt_path,v=>v.original_public_types=23);
 if(name==="missing_batch_latest27")edit("BATCH_RECEIPT.json",v=>delete v.guard27_consumption_snapshot);
 if(name==="omitted_added27_object"){F.members.delete(ap.retained.path);F.input.omission_markers.push({path:ap.retained.path,pin:ap.retained.pin,artifact_bytes_retained:true,catalogue:F.plan.prior_carrier_catalog,reason:"EXACT_PRIOR_PROVIDER_DUPLICATE"});}
 if(name==="missing_original27_qualification")F.del(ap.evidence.qualified_receipt.path);
 if(name==="source_consumed_controller_abort"){
  for(const path of Array.from(F.catalogue.keys()))if(/^source_\d+(?:_public_types)?\//.test(path)&&path!=="source_0/SOURCE_CONSUMED.json")F.del(path);
  F.del("BATCH_RECEIPT.json");F.del("FRESH_CACHE_MANIFEST.json");
  F.put("CONTROLLER_FAILURE.json",{schema:"P196_ORIGINAL_GUARD_CONTROLLER_FAILURE_V1",error_type:"SYNTHETIC_ONLY",message:"Synthetic stop after consumption and before process entry",consumed_markers:["source_0/SOURCE_CONSUMED.json"],confirmed_process_starts:[],automatic_retry_allowed:false,historical_registry_or_ledger_writes:0});
  for(const t of F.plan.targets.slice(1))F.put("source_"+t.index+"/UNINVOKED.json",{status:"EXPLICIT_UNINVOKED",source:t.source,module:t.module,role:t.role,reason:"Controller stopped before this scope-entry consumption marker"});
 }
 F.refresh();
 const old=JSON.stringify(planPin),replacement=JSON.stringify(H.textPin(F.planRaw));
 if(source.split(old).length!==2)throw Error("One fixture-only plan rebind");
 const observer=Function(source.replace(old,replacement)+";return observeOriginalGuard28;")();
 const r=await observer(F.planRaw,F.input,F.readMember);
 const good={all_pass:6,fresh_source0_rejected:0,fresh_type0_rejected:0,mixed_lineage4_rejected:4};
 let pass;if(name==="source_consumed_controller_abort")pass=r.status==="INCOMPLETE_ORIGINAL_EVIDENCE_PRESERVE_ONLY"&&r.adoptable_new_sources.length===0&&r.consumed_source_identities.length===1&&!r.complete_batch_and_cache_verified;
 else if(name in good)pass=r.status==="VERIFIED_ORIGINAL_PARTITION_ADOPTION_CANDIDATES"&&r.findings.length===0&&r.adoptable_new_sources.length===good[name];
 else pass=r.findings.length>0&&r.adoptable_new_sources.length===0;
 return{name,pass,status:r.status,comparisons:r.comparisons,findings:r.findings.length,first_findings:r.findings.slice(0,6),adoptable_count:r.adoptable_new_sources.length,consumed_count:r.consumed_source_identities.length,added25_object_read:F.readLog.includes(F.plan.adopted_guard25.retained.path),added27_object_read:F.readLog.includes(ap.retained.path),individual_dispositions:r.individual_dispositions.map(x=>({index:x.index,module:x.module,status:x.status})),fixture_only_plan_rebind:true,actual_evidence_used:false};
}
