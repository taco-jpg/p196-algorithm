
function buildGuard33SyntheticFixture(planTemplate,H,parentFixtureRaw,oldAddedFixtureRaw,newAddedFixtureRaw,newestAddedFixtureRaw,currentManifest,currentController,options={}){
 let baseRaw=parentFixtureRaw;
 const one=(a,b)=>{if(baseRaw.split(a).length!==2)throw Error("Unique synthetic adaptation "+a);baseRaw=baseRaw.replace(a,b);};
 for(const [a,b]of [
  ["function buildGuard29SyntheticFixture(","function buildGuard33BaseSyntheticFixture("],
  ["/p196-original-guard29-","/p196-original-guard33-"],
  ["ORIGINAL_GUARD29_SOURCE_BUILD","ORIGINAL_GUARD33_SOURCE_BUILD"],
  ["P196_ORIGINAL_GUARD29_COMPLETE_BATCH_V1","P196_ORIGINAL_GUARD33_COMPLETE_BATCH_V1"],
  ["P196_ORIGINAL_GUARD29_FRESH_CACHE_V1","P196_ORIGINAL_GUARD33_FRESH_CACHE_V1"],
  ["P196_GUARD29_ORIGINAL_RESULT_INPUT_V1","P196_GUARD33_ORIGINAL_RESULT_INPUT_V1"],
  ["saved_git_objects_copied:47","saved_git_objects_copied:54"],
  ["prior_ready_object_count:47,copied_dependency_count:47,native_objects_copied:22","prior_ready_object_count:54,copied_dependency_count:54,native_objects_copied:29"],
  ["required_prior_object_bytes:34252224","required_prior_object_bytes:37465576"]
 ])one(a,b);
 one(" const results=[],uninvoked=[],typed=[],fresh=[],sourceRaw={},driverRaw={};",
  " const added30=addGuard31SyntheticSavedObjects(P,H,put,restored);\n inventory.adopted_guard30_saved_objects=added30.inventory;\n for(const r of added30.records){restored.push(r);ready.add(r.module);}\n const added31=addGuard32SyntheticSavedObject(P,H,put,restored);\n inventory.adopted_guard31_saved_objects=added31.inventory;\n for(const r of added31.records){restored.push(r);ready.add(r.module);}\n const added32=addGuard33SyntheticSavedObjects(P,H,put,restored);\n inventory.adopted_guard32_saved_objects=added32.inventory;\n for(const r of added32.records){restored.push(r);ready.add(r.module);}\n put(P.omission_inventory_path,inventory);\n const results=[],uninvoked=[],typed=[],fresh=[],sourceRaw={},driverRaw={};");
 const base=Function(oldAddedFixtureRaw+"\n"+newAddedFixtureRaw+"\n"+newestAddedFixtureRaw+"\n"+baseRaw+";return buildGuard33BaseSyntheticFixture;")();
 const F=base(planTemplate,H,options),P=F.plan;
 const m={...JSON.parse(JSON.stringify(currentManifest)),build_order:F.json("MANIFEST.json").build_order,selection:P.selection};
 for(const k of ["guard24_consumption_snapshot","guard25_consumption_snapshot","guard26_consumption_snapshot","guard27_consumption_snapshot","guard28_consumption_snapshot","guard29_consumption_snapshot","guard30_consumption_snapshot","guard31_consumption_snapshot","guard32_consumption_snapshot","saved_affine_snapshot"])m[k]=P[k];
 m.current_consumption_context=P.current_consumption_context;
 m.adopted_guard30_descriptor=P.adopted_guard30.descriptor;m.adopted_guard30_retention=P.adopted_guard30.retained;
 m.adopted_guard31_descriptor=P.adopted_guard31.descriptor;m.adopted_guard31_retention=P.adopted_guard31.retained;
 m.adopted_guard32_descriptor=P.adopted_guard32.descriptor;m.adopted_guard32_retention=P.adopted_guard32.retained;
 P.manifest=F.put("MANIFEST.json",m);
 const a=F.json("AUTHORITY.json");a.current_consumption_context=P.current_consumption_context;a.guard29_consumption_snapshot=P.guard29_consumption_snapshot;a.guard30_consumption_snapshot=P.guard30_consumption_snapshot;a.guard31_consumption_snapshot=P.guard31_consumption_snapshot;a.guard32_consumption_snapshot=P.guard32_consumption_snapshot;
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
  x.guard32_consumption_snapshot=P.guard32_consumption_snapshot;x.adopted_guard32_descriptor=P.adopted_guard32.descriptor;x.adopted_guard32_restore_result=P.adopted_guard32.expected_result;
  if(path==="BATCH_RECEIPT.json")x.manifest=P.manifest;F.put(path,x);
 }
 F.planRaw=JSON.stringify(P,null,2)+"\n";F.refresh();return F;
}
