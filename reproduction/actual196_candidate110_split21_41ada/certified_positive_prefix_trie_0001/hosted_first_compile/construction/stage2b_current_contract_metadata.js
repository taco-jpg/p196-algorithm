function correctPositiveCurrentContract(state,H){
 const s=JSON.parse(JSON.stringify(state)),f=s.files,o=s.objects,c=s.config;
 const pin=p=>f[p].pin;
 function json(path,value){o[path]=value;const raw=JSON.stringify(value,null,2)+"\n";f[path]={raw,pin:H.pinText(raw)};}
 const oldContract=JSON.parse(JSON.stringify(f["compile_source/first_compile_contract.json"]));
 const oldPlan=JSON.parse(JSON.stringify(f["plan.json"]));
 const contract=o["compile_source/first_compile_contract.json"];
 const edits=[
 {field:"compiler_timeout_seconds",before:contract.compiler_timeout_seconds,after:120},
 {field:"scheduled_proof_stage_budget_seconds",before:contract.scheduled_proof_stage_budget_seconds,after:300},
 {field:"Root_source_API_commit",before:contract.Root_source_API_commit,after:c.Root_source_API_commit}];
 contract.compiler_timeout_seconds=120;contract.scheduled_proof_stage_budget_seconds=300;contract.Root_source_API_commit=c.Root_source_API_commit;
 json("compile_source/first_compile_contract.json",contract);
 function replace(path,from,to,label){
  const original=f[path],n=original.raw.split(from).length-1;if(n!==1)throw Error("narrow propagation "+path);
  const offset=original.raw.indexOf(from),raw=original.raw.slice(0,offset)+to+original.raw.slice(offset+from.length);
  if(raw.slice(0,offset)+from+raw.slice(offset+to.length)!==original.raw)throw Error("narrow inverse");
  f[path]={raw,pin:H.pinText(raw)};
  const operation={label,from,to,count:1,result_offsets:[offset],before:original.pin,after:f[path].pin};
  s.derivations.find(x=>x.path===path).operations.push(operation);
  const d=s.derivations.find(x=>x.path===path);d.result=f[path].pin;d.operation_count=d.operations.length;d.substitutions++;
  return operation;
 }
 replace("install_new_source.py",oldContract.pin.sha256,pin("compile_source/first_compile_contract.json").sha256,"propagate current contract resource/API metadata");
 const plan=o["plan.json"];plan.compile_contract_sha256=pin("compile_source/first_compile_contract.json").sha256;plan.installer_sha256=pin("install_new_source.py").sha256;
 const row=plan.compile_source_files.find(x=>x.path==="first_compile_contract.json");Object.assign(row,pin("compile_source/first_compile_contract.json"));
 json("plan.json",plan);
 replace("run_first_compile.py",oldPlan.pin.sha256,pin("plan.json").sha256,"propagate current contract and installer pins");
 s.author_metadata_correction={schema:"p196.positive_isolation26.author_prepublication_metadata_correction.v1",scope:"Three stale donor descriptors in the provisional compile contract, found by reading the newly derived data before final publication; no subject ran.",edits,old_contract:oldContract.pin,new_contract:pin("compile_source/first_compile_contract.json"),old_plan:oldPlan.pin,new_plan:pin("plan.json"),old_bytes_preserved:true,proof_source_changed:false,subject_executions:0,prior_accepted_checks_replayed:0};
 s.files["history/provisional_compile_contract_before_author_correction.json"]=oldContract;
 s.files["history/provisional_plan_before_author_correction.json"]=oldPlan;
 json("history/author_prepublication_contract_correction.json",s.author_metadata_correction);
 return s;
}
return correctPositiveCurrentContract;