
function buildGuard32SyntheticFixture(planTemplate,H,parentFixtureRaw,oldAddedFixtureRaw,newAddedFixtureRaw,currentManifest,currentController,options={}){
 let baseRaw=parentFixtureRaw;
 const one=(a,b)=>{if(baseRaw.split(a).length!==2)throw Error("Unique synthetic adaptation "+a);baseRaw=baseRaw.replace(a,b);};
 for(const [a,b]of [
  ["function buildGuard29SyntheticFixture(","function buildGuard32BaseSyntheticFixture("],
  ["/p196-original-guard29-","/p196-original-guard32-"],
  ["ORIGINAL_GUARD29_SOURCE_BUILD","ORIGINAL_GUARD32_SOURCE_BUILD"],
  ["P196_ORIGINAL_GUARD29_COMPLETE_BATCH_V1","P196_ORIGINAL_GUARD32_COMPLETE_BATCH_V1"],
  ["P196_ORIGINAL_GUARD29_FRESH_CACHE_V1","P196_ORIGINAL_GUARD32_FRESH_CACHE_V1"],
  ["P196_GUARD29_ORIGINAL_RESULT_INPUT_V1","P196_GUARD32_ORIGINAL_RESULT_INPUT_V1"],
  ["saved_git_objects_copied:47","saved_git_objects_copied:50"],
  ["prior_ready_object_count:47,copied_dependency_count:47,native_objects_copied:22","prior_ready_object_count:50,copied_dependency_count:50,native_objects_copied:25"],
  ["required_prior_object_bytes:34252224","required_prior_object_bytes:35332896"]
 ])one(a,b);
 one(" const results=[],uninvoked=[],typed=[],fresh=[],sourceRaw={},driverRaw={};",
  " const added30=addGuard31SyntheticSavedObjects(P,H,put,restored);\n inventory.adopted_guard30_saved_objects=added30.inventory;\n for(const r of added30.records){restored.push(r);ready.add(r.module);}\n const added31=addGuard32SyntheticSavedObject(P,H,put,restored);\n inventory.adopted_guard31_saved_objects=added31.inventory;\n for(const r of added31.records){restored.push(r);ready.add(r.module);}\n put(P.omission_inventory_path,inventory);\n const results=[],uninvoked=[],typed=[],fresh=[],sourceRaw={},driverRaw={};");
 const base=Function(oldAddedFixtureRaw+"\n"+newAddedFixtureRaw+"\n"+baseRaw+";return buildGuard32BaseSyntheticFixture;")();
 const F=base(planTemplate,H,options),P=F.plan;
 const m={...JSON.parse(JSON.stringify(currentManifest)),build_order:F.json("MANIFEST.json").build_order,selection:P.selection};
 for(const k of ["guard24_consumption_snapshot","guard25_consumption_snapshot","guard26_consumption_snapshot","guard27_consumption_snapshot","guard28_consumption_snapshot","guard29_consumption_snapshot","guard30_consumption_snapshot","guard31_consumption_snapshot","saved_affine_snapshot"])m[k]=P[k];
 m.current_consumption_context=P.current_consumption_context;
 m.adopted_guard30_descriptor=P.adopted_guard30.descriptor;m.adopted_guard30_retention=P.adopted_guard30.retained;
 m.adopted_guard31_descriptor=P.adopted_guard31.descriptor;m.adopted_guard31_retention=P.adopted_guard31.retained;
 P.manifest=F.put("MANIFEST.json",m);
 const a=F.json("AUTHORITY.json");a.current_consumption_context=P.current_consumption_context;a.guard29_consumption_snapshot=P.guard29_consumption_snapshot;a.guard30_consumption_snapshot=P.guard30_consumption_snapshot;a.guard31_consumption_snapshot=P.guard31_consumption_snapshot;
 P.frozen.authority=F.put("AUTHORITY.json",a);
 const act=F.json("ACTIVATE.json");act.manifest=P.manifest;act.authority=P.frozen.authority;const actPin=F.put("ACTIVATE.json",act);
 const cust=F.json("ACTIVATION_CUSTODY.json");cust.whole_activation=act;cust.authority=P.frozen.authority;
 cust.stage_files=cust.stage_files.map(r=>r.path===P.checkpoint_root+"/MANIFEST.json"?{...r,pin:P.manifest}:r.path===P.checkpoint_root+"/AUTHORITY.json"?{...r,pin:P.frozen.authority}:r);
 cust.whole_activation_commit.files[0].sha=actPin.git_blob;F.put("ACTIVATION_CUSTODY.json",cust);
 const prefix='save(OUT/"INPUTS_VERIFIED.json",',start=currentController.indexOf(prefix)+prefix.length,end=currentController.indexOf(')\n    return m',start);
 if(start<prefix.length||end<start)throw Error("Exact current input record boundary");
 const literal=currentController.slice(start,end).replace(/m\["([^"]+)"\]/g,(_,key)=>{if(!(key in m))throw Error("Fixture manifest field "+key);return JSON.stringify(m[key]);});
 F.put("INPUTS_VERIFIED.json",JSON.parse(literal));
 for(const path of ["BATCH_RECEIPT.json","FRESH_CACHE_MANIFEST.json"]){
  const x=F.json(path);x.guard29_consumption_snapshot=P.guard29_consumption_snapshot;
  x.guard30_consumption_snapshot=P.guard30_consumption_snapshot;x.adopted_guard30_descriptor=P.adopted_guard30.descriptor;x.adopted_guard30_restore_result=P.adopted_guard30.expected_result;
  x.guard31_consumption_snapshot=P.guard31_consumption_snapshot;x.adopted_guard31_descriptor=P.adopted_guard31.descriptor;x.adopted_guard31_restore_result=P.adopted_guard31.expected_result;
  if(path==="BATCH_RECEIPT.json")x.manifest=P.manifest;F.put(path,x);
 }
 F.planRaw=JSON.stringify(P,null,2)+"\n";F.refresh();return F;
}


async function runGuard32ChangedCase(source,plan,sourcePlanPin,H,parentFixtureRaw,oldAddedFixtureRaw,newAddedFixtureRaw,currentManifest,currentController,name){
 const allowed=["all50_and17_pass","missing_growth_object","corrupt_growth_object","missing_growth_retention","missing_latest31_batch_snapshot","wrong947_input_count","missing_growth_type_receipt","growth_omission_forbidden","source0_rejected_sixteen_blocked","source0_type_timeout_sixteen_blocked"];
 if(!allowed.includes(name))throw Error("Unknown focused32 case");
 const options=name==="source0_rejected_sixteen_blocked"?{sourceFail:0}:name==="source0_type_timeout_sixteen_blocked"?{typeTimeout:0}:{};
 const F=buildGuard32SyntheticFixture(plan,H,parentFixtureRaw,oldAddedFixtureRaw,newAddedFixtureRaw,currentManifest,currentController,options);
 const edit=(path,f)=>{const v=F.json(path);f(v);F.put(path,v);},ap=F.plan.adopted_guard31;
 if(name==="missing_growth_object")F.del(ap.providers[0].retained_path);
 if(name==="corrupt_growth_object"){const p=ap.providers[0].retained_path,b=new Uint8Array(F.members.get(p));b[0]^=1;F.members.set(p,b);}
 if(name==="missing_growth_retention")edit(F.plan.omission_inventory_path,v=>delete v.adopted_guard31_saved_objects);
 if(name==="missing_latest31_batch_snapshot")edit("BATCH_RECEIPT.json",v=>delete v.guard31_consumption_snapshot);
 if(name==="wrong947_input_count")edit("INPUTS_VERIFIED.json",v=>v.excluded_previously_entered_or_qualified_source_ids=946);
 if(name==="missing_growth_type_receipt")F.del(ap.evidence[0].type_receipt.path);
 if(name==="growth_omission_forbidden"){
  const p=ap.providers[0];F.del(p.retained_path);
  F.input.omission_markers.push({path:p.retained_path,pin:p.object,artifact_bytes_retained:true,catalogue:F.plan.prior_carrier_catalog,reason:"EXACT_PRIOR_PROVIDER_DUPLICATE"});
 }
 F.refresh();
 const old=JSON.stringify(sourcePlanPin);if(source.split(old).length!==2)throw Error("Unique fixture-only expected-plan rebind");
 const observe=Function(source.replace(old,JSON.stringify(H.textPin(F.planRaw)))+";return observeOriginalGuard32;")();
 const result=await observe(F.planRaw,F.input,F.readMember);
 let pass;
 if(name==="all50_and17_pass")pass=result.status==="VERIFIED_ORIGINAL_PARTITION_ADOPTION_CANDIDATES"&&result.findings.length===0&&result.adoptable_new_sources.length===17;
 else if(name==="source0_rejected_sixteen_blocked"||name==="source0_type_timeout_sixteen_blocked"){
  const target=name==="source0_rejected_sixteen_blocked"?"REJECTED":"IMPORT_TYPE_AUDIT_REJECTED";
  pass=result.status==="VERIFIED_ORIGINAL_PARTITION_ADOPTION_CANDIDATES"&&result.findings.length===0&&result.adoptable_new_sources.length===0&&result.individual_dispositions.length===17&&result.individual_dispositions[0].status===target&&result.individual_dispositions.slice(1).every(r=>r.status==="EXPLICIT_UNINVOKED");
 }else pass=result.findings.length>0&&result.adoptable_new_sources.length===0;
 return{name,pass,status:result.status,comparisons:result.comparisons,findings:result.findings.length,
  first_findings:result.findings.slice(0,5),adoptable_count:result.adoptable_new_sources.length,
  dispositions:result.individual_dispositions.map(r=>r.status),growth_object_read:F.readLog.includes(ap.providers[0].retained_path),
  fixture_only_expected_plan_rebind:true,actual32_evidence_used:false,source_provider_type_or_endpoint_execution:0};
}