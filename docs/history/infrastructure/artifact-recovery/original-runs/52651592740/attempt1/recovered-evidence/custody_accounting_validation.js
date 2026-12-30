function validateOriginal43(p){
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const equal=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 let checks=0;const require=(ok,label)=>{checks++;if(!ok)throw new Error(label);};
 const index=load(p+"file_index"),files=Object.fromEntries(index.files.map(x=>[x.path,x]));
 const pin=row=>({git_blob:row.git_blob,bytes:row.bytes,sha256:row.sha256});
 const textAt=path=>{require(!!files[path],"indexed "+path);const s=load(p+"text/"+files[path].git_blob);require(typeof s==="string","decoded "+path);return s;};
 const jsonAt=path=>JSON.parse(textAt(path));
 const m=load(p+"original_manifest"),old=load(p+"old_registry"),priorLedger=load(p+"old_ledger");
 require(old.length===874&&m.provider_count===874&&m.provider_raw_bytes===499201136,"old874 count/bytes");
 require(equal(m.providers,old)&&m.subjects.length===163,"old874 exact/163 selection");
 require(equal(m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}),"limits");
 const expectedRestore={status:"EXACT_ACCEPTED_COPIES",accepted_compiler_invocations:0,accepted_kernel_replays:0,objects:old.map(x=>({module:x.module,source:x.source,object:x.object,mode:"0444",provider:x.provider.kind}))};
 require(equal(jsonAt("originals/RESTORE_RECEIPT.json"),expectedRestore),"874 restore exact");
 const auth=jsonAt("originals/AUTHORIZATION.json");
 require(auth.owner==="/root"&&auth.head==="537dfe3809f84be83ea39509db1202dfcdf7af85"&&auth.plan_parent==="85df545c9888fcb136a5543364660ccf0c657b9f"&&auth.run_id==="52651592740"&&auth.accepted_provider_count===874&&auth.cumulative_consumed_count===452&&auth.accepted_provider_invocations===0,"authorization");
 require(equal(auth.targets,m.subjects.map(x=>x.source.git_blob)),"authorization targets");
 require(auth.manifest_sha256===files["originals/RESTORE_MANIFEST.json"].sha256,"authorization manifest");
 require(equal(auth.selection_pin,pin(files["originals/NATIVE43_FROZEN_SUBJECTS.json"]))&&equal(auth.continuation_pin,pin(files["originals/NATIVE43_CONTINUATION.json"])),"selection/continuation");
 require(priorLedger.consumed_source_ids.length===452&&new Set(priorLedger.consumed_source_ids).size===452,"prior consumption452");
 const available=new Set([...old.map(x=>x.module),"Std","Lean"]),rows=[],complete=[],blocked=[],installed=[],passed=[],consumed=[];
 for(let i=0;i<m.subjects.length;i++){
  const target=m.subjects[i],pre="originals/source_"+i+"/";
  const observed=Object.keys(files).filter(x=>x.startsWith(pre)).sort();
  const row={index:i,module:target.module,source:target.source,classification:null,raw_status:null,files:Object.fromEntries(observed.map(x=>[x.slice(pre.length),pin(files[x])]))};
  const missing=target.imports.filter(x=>!available.has(x));
  if(files[pre+"UNINVOKED.json"]){
   const item=jsonAt(pre+"UNINVOKED.json");
   require(observed.length===1&&missing.length>0,"blocked only "+i);
   require(equal(item,{status:"UNINVOKED_MISSING_ACCEPTED_SUPPLIER",module:target.module,source:target.source,missing_modules:missing,original_invocations:0}),"blocked exact "+i);
   blocked.push(item);row.classification="UNENTERED";row.raw_status=item.status;rows.push(row);continue;
  }
  require(missing.length===0,"available exact "+i);
  require(files[pre+"SOURCE_CONSUMED.json"]&&files[pre+"SOURCE.lean.txt"]&&files[pre+"RECEIPT.json"]&&files[pre+"STDOUT.txt"]&&files[pre+"STDERR.txt"],"complete original roles "+i);
  require(equal(pin(files[pre+"SOURCE.lean.txt"]),target.source),"exact source "+i);
  const marker=jsonAt(pre+"SOURCE_CONSUMED.json"),result=jsonAt(pre+"RECEIPT.json");
  require(marker.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&equal(marker.target,target)&&equal(marker.limits,m.limits)&&marker.reentry_allowed===false&&marker.unknown_outcome_requires_preservation===true&&Array.isArray(marker.command)&&marker.command.length===6&&equal(marker.command.slice(1,4),["-j","1","-o"])&&marker.command[5]===target.relative_source,"marker "+i);
  require(result.schema==="P196_SINGLE_NEW_CLOUD_ORIGINAL_V1"&&result.module===target.module&&equal(result.source,target.source)&&["PASS","REJECTED","TIMEOUT"].includes(result.status)&&Number.isInteger(result.exit_code)&&typeof result.elapsed_seconds==="number"&&result.elapsed_seconds>=0&&equal(result.limits,m.limits)&&result.original_invocations===1&&result.accepted_provider_invocations===0,"receipt "+i);
  for(const [field,file] of [["stdout","STDOUT.txt"],["stderr","STDERR.txt"]]){
   require(result[field].bytes===files[pre+file].bytes&&result[field].sha256===files[pre+file].sha256,"raw output "+i+" "+field);
  }
  const objPath=pre+target.module.split(".").at(-1)+".olean";
  if(files[objPath])require(equal(pin(files[objPath]),result.candidate_object),"candidate object "+i);
  else require(!("candidate_object" in result),"no missing object "+i);
  if(result.status==="PASS"){
   require(result.exit_code===0&&result.adoptable_object===true&&!!files[objPath]&&!!load(p+"published/"+files[objPath].git_blob),"published whole PASS "+i);
   const stdout=textAt(pre+"STDOUT.txt"),pattern=/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gs;
   const audits=[...stdout.matchAll(pattern)].map(a=>({declaration:a[1],axioms:a[2]===undefined?[]:a[2].split(",").map(x=>x.trim()).filter(Boolean)}));
   require(equal(audits.map(x=>x.declaration),target.audits)&&audits.every(x=>x.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a)))&&!stdout.includes("sorryAx")&&equal(audits,result.printed_axioms),"ordered audits "+i);
   const ins=jsonAt(pre+"INSTALLED_SUPPLIER.json");
   require(equal(ins,{module:target.module,source:target.source,object:result.candidate_object,audits:result.printed_axioms,mode:"0444",accepted_provider_invocations:0}),"installed "+i);
   installed.push(ins);available.add(target.module);
   passed.push({index:i,target,result,receipt:pin(files[pre+"RECEIPT.json"]),object:pin(files[objPath])});
  }else require(result.adoptable_object===false&&!files[pre+"INSTALLED_SUPPLIER.json"],"failed nonadoption "+i);
  consumed.push(target.source.git_blob);complete.push(result);row.classification="CONSUMED_COMPLETE";row.raw_status=result.status;rows.push(row);
 }
 const batch=jsonAt("originals/BATCH_RECEIPT.json");
 require(equal(batch,{results:complete,selected_source_count:163,uninvoked:blocked.map(x=>x.source.git_blob),blocked,installed_new_suppliers:installed,accepted_provider_invocations:0,automatic_reentry_allowed:false}),"raw batch exact");
 const totals={selected_count:163,consumed_count:consumed.length,consumed_complete_count:complete.length,consumed_unknown_count:0,unentered_count:blocked.length,blocked_count:blocked.length,unreached_count:0,pass_count:passed.length,rejected_count:complete.filter(x=>x.status==="REJECTED").length,timeout_count:complete.filter(x=>x.status==="TIMEOUT").length,ordered_clean_audit_count:passed.reduce((s,x)=>s+x.result.printed_axioms.length,0),adopted_pass_count:passed.length,new_object_bytes:passed.reduce((s,x)=>s+x.object.bytes,0),accepted_after:874+passed.length,provider_raw_bytes:old.reduce((s,x)=>s+x.object.bytes,0)+passed.reduce((s,x)=>s+x.object.bytes,0),cumulative_consumed_count:new Set([...priorLedger.consumed_source_ids,...consumed]).size};
 require(totals.consumed_count===60&&totals.pass_count===41&&totals.rejected_count===19&&totals.timeout_count===0&&totals.blocked_count===103&&totals.ordered_clean_audit_count===182&&totals.new_object_bytes===25192208&&totals.accepted_after===915&&totals.provider_raw_bytes===524393344&&totals.cumulative_consumed_count===512,"exact totals");
 require(consumed.every(x=>!priorLedger.consumed_source_ids.includes(x))&&new Set(consumed).size===60,"no replay");
 const registry=[...old,...passed.map(({target,result,receipt})=>({module:target.module,source:target.source,imports:target.imports,object:result.candidate_object,destination:target.module.replaceAll(".","/")+".olean",provider:{kind:"direct_authenticated_git_blob",object_blob:result.candidate_object,receipt,receipt_mode:"native",adoptable_object_required:true,original_run:52651592740,original_job:162937913786}}))];
 require(new Set(registry.map(x=>x.module)).size===915&&equal(registry.slice(0,874),old),"915 exact old rows");
 store(p+"validated_accounting",{schema:"P196_NATIVE43_RUNTIME_INDEPENDENT_CUSTODY_CHECK_V1",checks,totals,dispositions:rows,consumed_source_ids:consumed,consumed_unknown_source_ids:[],passed,accepted_replays:0,compiler_invocations_for_custody:0,original_batch_reconstructed:false});
 store(p+"registry915_data",registry);
 return {checks,totals,adoptedIndices:passed.map(x=>x.index)};
}
