async function runGuard29ChangedCase(source,plan,sourcePlanPin,H,build,name){
 const cases={all_pass:{},source3_rejected:{sourceFail:3},missing_added28_object:{},missing_affine_guards_object:{},wrong_affine_credit:{},missing_batch_latest28:{},affine_object_omission_attempt:{}};
 if(!(name in cases))throw Error("Unknown changed-scope case");
 const F=build(plan,H,cases[name]),ap=F.plan.adopted_guard28,af=F.plan.saved_affine;
 const edit=(path,f)=>{const v=F.json(path);f(v);F.put(path,v);};
 if(name==="missing_added28_object")F.del(ap.retained.path);
 if(name==="missing_affine_guards_object")F.del(af.providers[4].retained_path);
 if(name==="wrong_affine_credit")edit("BATCH_RECEIPT.json",v=>v.affine_new_mathematical_or_full_type_credit=1);
 if(name==="missing_batch_latest28")edit("BATCH_RECEIPT.json",v=>delete v.guard28_consumption_snapshot);
 if(name==="affine_object_omission_attempt"){const p=af.providers[4];F.members.delete(p.retained_path);F.input.omission_markers.push({path:p.retained_path,pin:p.object,artifact_bytes_retained:true,catalogue:F.plan.prior_carrier_catalog,reason:"EXACT_PRIOR_PROVIDER_DUPLICATE"});}
 F.refresh();
 const old=JSON.stringify(sourcePlanPin),replacement=JSON.stringify(H.textPin(F.planRaw));
 if(source.split(old).length!==2)throw Error("One fixture-only immutable plan rebind");
 const observer=Function(source.replace(old,replacement)+";return observeOriginalGuard29;")();
 const r=await observer(F.planRaw,F.input,F.readMember);
 const expected=name==="all_pass"?14:name==="source3_rejected"?3:null;
 const pass=expected===null?r.findings.length>0&&r.adoptable_new_sources.length===0:r.status==="VERIFIED_ORIGINAL_PARTITION_ADOPTION_CANDIDATES"&&r.findings.length===0&&r.adoptable_new_sources.length===expected;
 return{name,pass,status:r.status,comparisons:r.comparisons,findings:r.findings.length,first_findings:r.findings.slice(0,4),adoptable_count:r.adoptable_new_sources.length,consumed_count:r.consumed_source_identities.length,added28_object_read:F.readLog.includes(ap.retained.path),all_affine_objects_read:af.providers.every(p=>F.readLog.includes(p.retained_path)),individual_dispositions:r.individual_dispositions.map(x=>({index:x.index,status:x.status})),fixture_only_expected_plan_rebind:true,actual_evidence_used:false,source_provider_type_or_endpoint_execution:0};
}
