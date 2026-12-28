function bindSinkPrograms(K) {
 const H=eval(load("rootHashModuleCode")+";({describe})"), S=load(K+"_data"),C=S.configuration;
 const out=JSON.parse(JSON.stringify(load(K+"_program_base")));
 function put(path,v){const raw=typeof v==="string"?v:JSON.stringify(v,null,2)+"\n";S.texts[path]=raw;S.pins[path]=H.describe(raw);if(typeof v!=="string")S.json[path]=v;return S.pins[path];}
 function edit(path,a,b,n){let raw=out.raws[path];const k=raw.split(a).length-1;if(k!==n)throw Error(path+" bind "+a.slice(0,80)+" "+k+" != "+n);raw=raw.split(a).join(b);out.records[path].operations.push({before:a,after:b,occurrences:k});out.raws[path]=raw;out.records[path].after=H.describe(raw);}
 function hash(path,old,dep,n){edit(path,old,S.pins[dep].sha256,n);}
 function done(path){put(path,out.raws[path]);}
 hash("require_dependency_FULL.py","df1b97a3dbadcd94a899dc0db1cb756f3c0d7ba976561817be548198fb3e19ea","dependency_gate.json",1);
 hash("require_dependency_FULL.py","b6f902cfa0d0dbcd199d11dba1fe88cd1c82ecc92d6eb58086a8a904d7b10031","source_API_binding.json",1);
 done("require_dependency_FULL.py");
 for(const path of ["compile_new_module.py","restore_inputs.py","install_new_source.py","official/run_same_object.py","run_first_compile.py"])hash(path,"3a3b97a58b340e8e6182eeea7969b77f7fcb927b6d783e85fee48507d97168db","require_dependency_FULL.py",1);
 hash("compile_new_module.py","c15b23ce12e248347691c1fe1d02be91338540e9732dde4d0b45bddd5f99ef19","compile_inputs/imports.json",1);
 hash("compile_new_module.py","a6995847759ae4321d3f8c04cbf27385375c09f2b9a19358d4fafb5e7ad66e3c","compile_inputs/execution_inputs.json",1);done("compile_new_module.py");
 hash("restore_inputs.py","16c38fa0078c846c42469917b7c3a0e62a47e4c2d31130eb05f6e9ce5ab15f67","requirements.json",2);
 hash("restore_inputs.py","7ea9e9f7ea7f07ba55156d36312740e4fd3b918ef3340bdc638315874eba9fc4","checkout_payload_index.json",1);
 edit("restore_inputs.py","CHECKOUT_INDEX_BYTES = 5106","CHECKOUT_INDEX_BYTES = "+S.pins["checkout_payload_index.json"].bytes,1);
 edit("restore_inputs.py","3e9d36fc3179105a53df067bb692884af1131746",S.json["checkout_payload_index.json"].git_tree,1);done("restore_inputs.py");
 done("official/replay_owned_module.py");
 const mat={schema:"p196.sparse_safety_sink0001.first_compile.source_materialization_contract.v1",status:"FROZEN_NEW_SOURCE_INSTALLATION_AFTER_GENUINE_DEPENDENCY_FULL",source:C.source,module:C.module,source_API:C.Root_source_API,independent_source_API:C.peer_source_API,source_boundary_commit:C.source_publication.commit,target_source_path:C.project+"/"+C.module.split(".").join("/")+".lean",target_object_path:C.project+"/"+C.module.split(".").join("/")+".olean",source_package_path:"source/"+C.name+".lean",required_new_source_absent:true,required_new_object_absent:true,required_history_absent:true,dependency_gate:S.pins["dependency_gate.json"],gate_helper:S.pins["require_dependency_FULL.py"],protected_before_source_paths:50,protected_after_source_paths:51,protected_inputs:S.pins["compile_inputs/execution_inputs.json"],copy_inputs:["imports.json","execution_inputs.json"].map(name=>({package_path:"compile_inputs/"+name,runtime_path:C.root+"/first_compile/compile_inputs/"+name,...S.pins["compile_inputs/"+name]})),old_source_rewrites:0,old_import_builds:0,current_execution_authorized:false,finalization:"Both dependency FULL and current source/API authorities are genuine. Independent operations review, Root adoption and a separate execution reservation remain mandatory."};
 put("source_materialization_contract.json",mat);
 hash("install_new_source.py","34adec670706c8e76221887d790c6a49f9fe3757c62821a9b53dc79ed312be35","source_materialization_contract.json",1);done("install_new_source.py");
 for(const [old,dep]of [["16c38fa0078c846c42469917b7c3a0e62a47e4c2d31130eb05f6e9ce5ab15f67","requirements.json"],["2494a8134eb63cf502e2a89d05e964909a1e12893acdd4416050efe3a878f8ff","import_inventory.json"],["db52fecf56c445e476f335c89db01cc9ccddb2491bbb9e798379342a94f520af","endpoint_plan.json"],["0d6cb65fd1df5d3682287d706a6f6391fc57a44b942cdd8979920bbcca0a0a25","official/replay_owned_module.py"],["95f2632c303646835e7179ee85cc4a9297f9d06b441b78494e9a12fa2781e8e8","compile_new_module.py"]])hash("official/run_same_object.py",old,dep,1);
 done("official/run_same_object.py");done("transport/emit_owned_directory.py");done("transport/decode_owned_directory.js");
 S.programs=out;store(K+"_package_work",S);
 return{files:Object.keys(S.texts).length,gate:S.pins["require_dependency_FULL.py"],official:S.pins["official/run_same_object.py"]};
}
