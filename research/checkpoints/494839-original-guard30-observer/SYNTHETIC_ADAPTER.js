function buildGuard30SyntheticFixture(planTemplate,H,parentFixtureRaw,currentManifest,currentController){
 let parent=parentFixtureRaw;
 const changes=[
  ["function buildGuard29SyntheticFixture(","function buildGuard30BaseSyntheticFixture("],
  ["/p196-original-guard29-","/p196-original-guard30-"],
  ["ORIGINAL_GUARD29_SOURCE_BUILD","ORIGINAL_GUARD30_SOURCE_BUILD"],
  ["P196_ORIGINAL_GUARD29_COMPLETE_BATCH_V1","P196_ORIGINAL_GUARD30_COMPLETE_BATCH_V1"],
  ["P196_ORIGINAL_GUARD29_FRESH_CACHE_V1","P196_ORIGINAL_GUARD30_FRESH_CACHE_V1"],
  ["P196_GUARD29_ORIGINAL_RESULT_INPUT_V1","P196_GUARD30_ORIGINAL_RESULT_INPUT_V1"]
 ];
 for(const [a,b] of changes){if(parent.split(a).length!==2)throw Error("Unique synthetic namespace "+a);parent=parent.replace(a,b);}
 const base=Function(parent+";return buildGuard30BaseSyntheticFixture;")(),F=base(planTemplate,H),P=F.plan;
 const m={...JSON.parse(JSON.stringify(currentManifest)),build_order:F.json("MANIFEST.json").build_order,selection:P.selection};
 for(const k of ["guard24_consumption_snapshot","guard25_consumption_snapshot","guard26_consumption_snapshot","guard27_consumption_snapshot","guard28_consumption_snapshot","guard29_consumption_snapshot","saved_affine_snapshot"])m[k]=P[k];
 m.current_consumption_context=P.current_consumption_context;
 P.manifest=F.put("MANIFEST.json",m);
 const a=F.json("AUTHORITY.json");a.current_consumption_context=P.current_consumption_context;a.guard29_consumption_snapshot=P.guard29_consumption_snapshot;
 P.frozen.authority=F.put("AUTHORITY.json",a);
 const act=F.json("ACTIVATE.json");act.manifest=P.manifest;act.authority=P.frozen.authority;const actPin=F.put("ACTIVATE.json",act);
 const cust=F.json("ACTIVATION_CUSTODY.json");cust.whole_activation=act;cust.authority=P.frozen.authority;
 cust.stage_files=cust.stage_files.map(r=>r.path===P.checkpoint_root+"/MANIFEST.json"?{...r,pin:P.manifest}:r.path===P.checkpoint_root+"/AUTHORITY.json"?{...r,pin:P.frozen.authority}:r);
 cust.whole_activation_commit.files[0].sha=actPin.git_blob;F.put("ACTIVATION_CUSTODY.json",cust);
 const prefix='save(OUT/"INPUTS_VERIFIED.json",',start=currentController.indexOf(prefix)+prefix.length,end=currentController.indexOf(')\n    return m',start);
 if(start<prefix.length||end<start)throw Error("Exact emitted input record boundary");
 const literal=currentController.slice(start,end).replace(/m\["([^"]+)"\]/g,(_,key)=>{if(!(key in m))throw Error("Fixture manifest field "+key);return JSON.stringify(m[key]);});
 F.put("INPUTS_VERIFIED.json",JSON.parse(literal));
 for(const path of ["BATCH_RECEIPT.json","FRESH_CACHE_MANIFEST.json"]){const x=F.json(path);x.guard29_consumption_snapshot=P.guard29_consumption_snapshot;if(path==="BATCH_RECEIPT.json")x.manifest=P.manifest;F.put(path,x);}
 F.planRaw=JSON.stringify(P,null,2)+"\n";F.refresh();return F;
}
async function runGuard30ChangedCase(source,plan,sourcePlanPin,H,build,parentFixtureRaw,manifest,controller,name){
 if(!["current_all_pass","wrong941_context","missing_batch_latest29","rejected266a_source0"].includes(name))throw Error("Unknown changed scope");
 const F=build(plan,H,parentFixtureRaw,manifest,controller);
 const edit=(path,f)=>{const v=F.json(path);f(v);F.put(path,v);};
 if(name==="wrong941_context")edit("INPUTS_VERIFIED.json",v=>v.current_consumption_context=F.plan.prior_guard29_qualification.prior_context);
 if(name==="missing_batch_latest29")edit("BATCH_RECEIPT.json",v=>delete v.guard29_consumption_snapshot);
 if(name==="rejected266a_source0")edit("source_0/SOURCE_CONSUMED.json",v=>v.target.source=F.plan.prior_guard29_qualification.consumed[0].source);
 F.refresh();
 const old=JSON.stringify(sourcePlanPin);if(source.split(old).length!==2)throw Error("Unique fixture-only expected plan binding");
 const observe=Function(source.replace(old,JSON.stringify(H.textPin(F.planRaw)))+";return observeOriginalGuard30;")();
 const r=await observe(F.planRaw,F.input,F.readMember),success=name==="current_all_pass";
 const pass=success?r.status==="VERIFIED_ORIGINAL_PARTITION_ADOPTION_CANDIDATES"&&r.findings.length===0&&r.adoptable_new_sources.length===14:r.findings.length>0&&r.adoptable_new_sources.length===0;
 return{name,pass,status:r.status,comparisons:r.comparisons,findings:r.findings.length,first_findings:r.findings.slice(0,4),adoptable_count:r.adoptable_new_sources.length,current_input_record_read:F.readLog.includes("INPUTS_VERIFIED.json"),fixture_only_expected_plan_rebind:true,actual_evidence_used:false,source_provider_type_or_endpoint_execution:0};
}
