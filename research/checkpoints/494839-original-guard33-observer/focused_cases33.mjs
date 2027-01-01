async function runGuard33ChangedCase(source,plan,sourcePlanPin,H,baseRaw,fixture30,fixture31,fixture32,adapter,currentManifest,currentController,name){
const allowed=["all54_fourteen_pass","missing_index15_object","corrupt_index15_object","missing_index15_type_receipt","added32_omission_forbidden","missing_latest32_batch_snapshot","wrong953_input_count"];
if(!allowed.includes(name))throw Error("Unknown focused33 case");
const build=Function(adapter+";return buildGuard33SyntheticFixture;")();
const F=build(plan,H,baseRaw,fixture30,fixture31,fixture32,currentManifest,currentController);
const edit=(path,f)=>{const v=F.json(path);f(v);F.put(path,v);},ap=F.plan.adopted_guard32,p=ap.providers[3];
if(name==="missing_index15_object")F.del(p.retained_path);
if(name==="corrupt_index15_object"){const raw=new Uint8Array(F.members.get(p.retained_path));raw[0]^=1;F.members.set(p.retained_path,raw);}
if(name==="missing_index15_type_receipt")F.del(ap.evidence[3].type_receipt.path);
if(name==="added32_omission_forbidden"){F.del(p.retained_path);F.input.omission_markers.push({path:p.retained_path,pin:p.object,artifact_bytes_retained:true,catalogue:F.plan.prior_carrier_catalog,reason:"EXACT_PRIOR_PROVIDER_DUPLICATE"});}
if(name==="missing_latest32_batch_snapshot")edit("BATCH_RECEIPT.json",v=>delete v.guard32_consumption_snapshot);
if(name==="wrong953_input_count")edit("INPUTS_VERIFIED.json",v=>v.excluded_previously_entered_or_qualified_source_ids=952);
F.refresh();const old=JSON.stringify(sourcePlanPin);if(source.split(old).length!==2)throw Error("Unique synthetic-only plan rebind");
const observe=Function(source.replace(old,JSON.stringify(H.textPin(F.planRaw)))+";return observeOriginalGuard33;")();
const result=await observe(F.planRaw,F.input,F.readMember);
const pass=name==="all54_fourteen_pass"?result.status==="VERIFIED_ORIGINAL_PARTITION_ADOPTION_CANDIDATES"&&result.findings.length===0&&result.adoptable_new_sources.length===14:result.findings.length>0&&result.adoptable_new_sources.length===0;
return{name,pass,status:result.status,comparisons:result.comparisons,findings:result.findings.length,first_findings:result.findings.slice(0,6),adoptable_count:result.adoptable_new_sources.length,dispositions:result.individual_dispositions.map(r=>r.status),new_original_indices:ap.providers.map(r=>r.original_index),copied_indices:ap.providers.map(r=>r.index),four_object_reads:ap.providers.map(r=>F.readLog.includes(r.retained_path)),synthetic_only_expected_plan_rebind:true,actual33_evidence_used:false,source_provider_type_or_endpoint_execution:0};
}
