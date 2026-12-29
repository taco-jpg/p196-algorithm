async function start(a){
 const W=eval("("+load("WriteBlobFunction")+")");
 const dir="/workspace/scratch/0650993c5835/.root-epsilon-native";
 const p=JSON.parse(JSON.stringify(load("QHistoryPlan515Object")));
 p.module=a.module;p.attempt=a.attempt;p.source_commit=a.commit===undefined?null:a.commit;
 p.publication_base_commit="a6b52ec4344af5c0b1a5f6edc69976b17d1bcf2e";
 p.lean_root=load("LocalRuntime525Root");p.exact_runtime_relocation={shared_libraries:load("LocalRuntime525RelocationRecord"),standard_objects:load("LocalRuntime525FullCopyRecord"),original_checker_unchanged:true,source_objects_changed:0};
 p.import_reuse_policy={compile_import_trust:1,audit_import_trust:1,providers_previously_kernel_accepted:true,provider_exact_hash_checks_retained:true,official_new_object_replay_unchanged:true,selection:load("ReuseImportsNativeDriver525DeltaRecord")};
 p.resource_observer={path:load("NativeObserver525Path"),identity:load("NativeObserver525BodyRecord"),driver_path:load("ReuseImportsNativeDriver525Path"),driver_identity:load("ReuseImportsNativeDriver525Record"),sampling_seconds:1,gate_commands_limits_and_inputs_changed:false};
 p.source={path:dir+"/"+a.key+".lean",identity:load(a.sourceKey+"Record")};
 p.audit={path:dir+"/"+a.key+"Audit.lean",identity:load(a.auditKey+"Record")};
 p.context_receipt=dir+"/"+(a.contextFile||"ReturnCombinedContext514.json");p.context_pin=load((a.contextKey||"ReturnCombinedContext514")+"Record");
 const body=load(a.sourceKey);
 p.imports=[...body.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]);
 p.endpoints=[...body.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1].includes(".")?x[1]:a.module+"."+x[1]);
 p.accepted_new_modules=a.accepted||load("CurrentAcceptedEpsilonPlans515");
 if(a.endpoints)p.endpoints=a.endpoints;
 if(a.measure)p.resource_measurement={wrapper:"/usr/bin/time -v",log:dir+"/"+a.attempt+"-resource.log"};
 if(!p.source.identity||!p.audit.identity||!p.context_pin||!p.endpoints.length)throw Error("Missing plan input "+a.key);
 store(a.key+"PlanObject",p);await W(a.key+"Plan",JSON.stringify(p,null,2)+"\n");
 const rows=[{sha:p.source.identity.git_blob,path:p.source.path},{sha:p.audit.identity.git_blob,path:p.audit.path},{sha:load(a.key+"PlanRecord").git_blob,path:dir+"/"+a.key+"Plan.json"}];
 for(let i=0;i<rows.length;i++){const body=i===0?load(a.sourceKey):i===1?load(a.auditKey):load(a.key+"Plan");await tools.apply_patch("*** Begin Patch\n*** Add File: /workspace/scratch/0650993c5835/.p196-runtime/blob-"+rows[i].sha+".json\n+"+JSON.stringify(body)+"\n*** End Patch");}
 const rowsPath=dir+"/"+a.key+"Rows.json";
 await tools.apply_patch("*** Begin Patch\n*** Add File: "+rowsPath+"\n+"+JSON.stringify(rows)+"\n*** End Patch");
 const shellQuote=x=>"'"+x.replace(/'/g,"'\\''")+"'";
 const mat=await tools.exec_command({cmd:"python3 "+shellQuote(dir+"/materialize_frozen_inputs.py")+" --rows "+shellQuote(rowsPath),workdir:"/",max_output_tokens:1500});
 if(mat.exit_code!==0)throw Error(mat.output);
 store(a.key+"Materialize",mat);
 const run=await tools.exec_command({cmd:(a.measure?"/usr/bin/time -v -o "+shellQuote(dir+"/"+a.attempt+"-resource.log")+" ":"")+"python3 "+shellQuote(load("NativeObserver525Path"))+" --plan "+shellQuote(dir+"/"+a.key+"Plan.json")+" --out "+shellQuote(dir+"/"+a.attempt)+" > "+shellQuote(dir+"/"+a.attempt+"-controller.log")+" 2>&1",workdir:"/",yield_time_ms:1000,max_output_tokens:1000});
 store(a.key+"Exec",run);
 return {plan:load(a.key+"PlanRecord"),module:p.module,endpoints:p.endpoints,execution:run};
}
