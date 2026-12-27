function applyCurrentConsumerCorrection(original,identity){
 const files={...original},operations=[],checks=[];
 const ck=(id,ok,details)=>checks.push({id,pass:!!ok,...details});
 function edit(path,from,to,count=1){
  const before=files[path],hits=[];let i=0;while((i=before.indexOf(from,i))!==-1){hits.push(i);i+=from.length;}
  ck("occurrences:"+path+":"+operations.length,hits.length===count,{expected:count,observed:hits.length});
  if(hits.length!==count)throw Error("Exact replacement count "+path);
  let after=before.split(from).join(to);const positions=hits.map((x,n)=>({before:x,after:x+n*(to.length-from.length)}));
  let inverse=after;for(const p of positions.slice().reverse()){if(inverse.slice(p.after,p.after+to.length)!==to)throw Error("Inverse span mismatch");inverse=inverse.slice(0,p.after)+from+inverse.slice(p.after+to.length);}
  ck("inverse:"+path+":"+operations.length,inverse===before,{before:identity(before),after:identity(after)});
  operations.push({path,from,to,count,positions,before:identity(before),after:identity(after)});files[path]=after;
 }
 edit("compile_source/harness/compile_new_module.py","len(rows)!=76","len(rows)!=78");
 edit("compile_source/harness/compile_new_module.py",'len({row["path"] for row in rows})!=76','len({row["path"] for row in rows})!=78');
 edit("restore_inputs.py","'source_object_import_pairs': 38","'source_object_import_pairs': 39");
 const oldStatus="BOUND_38_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION",newStatus="BOUND_39_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION";
 const oldDirect='["P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeAcceptanceCacheTrace", "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeFiniteLabelAgreement"]',newDirect='["P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSampleUnitContinuation"]';
 for(const path of ["run_first_compile.py","run_first_compile.py.template"]){edit(path,oldStatus,newStatus);edit(path,oldDirect,newDirect);}
 const contract=JSON.parse(files["compile_source/first_compile_contract.json"]);contract.harness_sha256=identity(files["compile_source/harness/compile_new_module.py"]).sha256;files["compile_source/first_compile_contract.json"]=JSON.stringify(contract,null,2)+"\n";
 edit("install_new_source.py",identity(original["compile_source/first_compile_contract.json"]).sha256,identity(files["compile_source/first_compile_contract.json"]).sha256);
 const plan=JSON.parse(files["plan.json"]);
 for(const [path,key] of [["compile_source/harness/compile_new_module.py","harness_sha256"],["compile_source/first_compile_contract.json","compile_contract_sha256"],["install_new_source.py","installer_sha256"],["restore_inputs.py","restorer_sha256"]])plan[key]=identity(files[path]).sha256;
 for(const row of plan.compile_source_files){const path="compile_source/"+row.path;if(files[path]!==original[path]){const pin=identity(files[path]);row.sha256=pin.sha256;row.bytes=pin.bytes;}}
 files["plan.json"]=JSON.stringify(plan,null,2)+"\n";
 edit("run_first_compile.py","PLAN_SHA = '"+identity(original["plan.json"]).sha256+"'","PLAN_SHA = '"+identity(files["plan.json"]).sha256+"'");
 ck("rendered_template_exact",files["run_first_compile.py.template"].replace("__PLAN_SHA256__",identity(files["plan.json"]).sha256)===files["run_first_compile.py"],{});
 return {files,operations,checks};
}
return applyCurrentConsumerCorrection;