async function runGuard25FocusedCase(source,plan,planPin,H,build,name){
 const cases={all_pass:{},source0_rejected:{sourceFail:0},type0_rejected:{typeFail:0},wrong_batch_latest_snapshot:{},wrong_cache_latest_snapshot:{},wrong_restoration_schema:{}};
 if(!(name in cases))throw Error("Unknown focused case");
 const F=build(plan,H,cases[name]),edit=(path,f)=>{const v=F.json(path);f(v);F.put(path,v);};
 if(name==="wrong_batch_latest_snapshot")edit("BATCH_RECEIPT.json",v=>v.guard24_consumption_snapshot={...v.guard24_consumption_snapshot,adoption:H.textPin("SYNTHETIC_WRONG_LATEST_ADOPTION")});
 if(name==="wrong_cache_latest_snapshot")edit("FRESH_CACHE_MANIFEST.json",v=>delete v.guard24_consumption_snapshot);
 if(name==="wrong_restoration_schema")edit("RESTORED_GUARD23_SUBSET.json",v=>v.schema="P196_ORIGINAL_GUARD25_EXACT_SUBSET_COPY_RESULT_V1");
 F.refresh();
 const old=JSON.stringify({git_blob:planPin.git_blob,bytes:planPin.bytes,sha256:planPin.sha256}),neu=JSON.stringify(H.textPin(F.planRaw));
 if(source.split(old).length!==2)throw Error("One fixture-only plan rebind");
 const observe=eval("(()=>{"+source.replace(old,neu)+";return observeOriginalGuard25;})()");
 const r=await observe(F.planRaw,F.input,F.readMember),negative=name.startsWith("wrong_"),expected=name==="all_pass"?7:0;
 const pass=negative?r.findings.length>0&&r.adoptable_new_sources.length===0:r.status==="VERIFIED_ORIGINAL_PARTITION_ADOPTION_CANDIDATES"&&r.findings.length===0&&r.adoptable_new_sources.length===expected;
 return{name,pass,status:r.status,comparisons:r.comparisons,findings:r.findings.length,first_findings:r.findings.slice(0,3),adoptable_count:r.adoptable_new_sources.length,consumed_count:r.consumed_source_identities.length,fixture_only_plan_rebind:true,actual_evidence_used:false};
}
