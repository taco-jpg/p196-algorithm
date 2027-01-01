async function runGuard26FocusedCase(source,plan,planPin,H,build,name){
 const cases={all_pass:{},fresh_source0_rejected:{sourceFail:0},fresh_type0_rejected:{typeFail:0},missing_added_object:{},wrong_added_restore_scope:{},wrong_batch_latest25:{},omitted_added_object:{},missing_original25_qualification:{}};
 if(!(name in cases))throw Error("Unknown focused case");
 const F=build(plan,H,cases[name]),ap=F.plan.adopted_guard25,edit=(path,f)=>{const v=F.json(path);f(v);F.put(path,v);};
 if(name==="missing_added_object")F.del(ap.retained.path);
 if(name==="wrong_added_restore_scope")edit(ap.restore_receipt_path,v=>v.original_public_types=9);
 if(name==="wrong_batch_latest25")edit("BATCH_RECEIPT.json",v=>delete v.guard25_consumption_snapshot);
 if(name==="omitted_added_object"){F.members.delete(ap.retained.path);F.input.omission_markers.push({path:ap.retained.path,pin:ap.retained.pin,artifact_bytes_retained:true,catalogue:F.plan.prior_carrier_catalog,reason:"EXACT_PRIOR_PROVIDER_DUPLICATE"});}
 if(name==="missing_original25_qualification")F.del(ap.evidence.qualified_receipt.path);
 F.refresh();
 const old=JSON.stringify(planPin),replacement=JSON.stringify(H.textPin(F.planRaw));
 if(source.split(old).length!==2)throw Error("One fixture-only plan rebind");
 const observer=Function(source.replace(old,replacement)+";return observeOriginalGuard26;")();
 const r=await observer(F.planRaw,F.input,F.readMember);
 const positive=["all_pass","fresh_source0_rejected","fresh_type0_rejected"].includes(name),expected=name==="all_pass"?6:0;
 const pass=positive?r.status==="VERIFIED_ORIGINAL_PARTITION_ADOPTION_CANDIDATES"&&r.findings.length===0&&r.adoptable_new_sources.length===expected:r.findings.length>0&&r.adoptable_new_sources.length===0;
 return{name,pass,status:r.status,comparisons:r.comparisons,findings:r.findings.length,first_findings:r.findings.slice(0,4),adoptable_count:r.adoptable_new_sources.length,consumed_count:r.consumed_source_identities.length,added_object_read:F.readLog.includes(ap.retained.path),fixture_only_plan_rebind:true,actual_evidence_used:false};
}
