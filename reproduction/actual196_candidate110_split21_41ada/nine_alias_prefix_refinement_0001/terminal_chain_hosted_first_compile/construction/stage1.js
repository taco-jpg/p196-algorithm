function buildTerminalChainData(i,s,root,H){
 const files={},J=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x));
 const api=JSON.parse(root.raw),old=JSON.parse(i["accepted/plan.json"].raw);
 const C={name:"NineAliasTerminalChain0001",module:api.module,namespace:"Agent104.DFASafety.NativeRefinements.NineAliasTerminalChain0001",slug:"nine-alias-terminal-chain-0001",runtime:"nine_alias_terminal_chain_0001/first_compile",package:"reproduction/actual196_candidate110_split21_41ada/nine_alias_prefix_refinement_0001/terminal_chain_hosted_first_compile",source_prefix:api.source_prefix,source_commit:api.source_commit,source_tree:api.source_tree,peer_commit:root.commit,peer_readback:null,Root_commit:root.commit,Root_tree:root.tree,source:s.source.pin,peer:root.pin,Root:root.pin,source_API_status:api.status,Root_API_status:api.status,source_API_roles_alias_one_exact_Root_record:true,donor_commit:"fe247ca07d98dc8d7978912f1e4608309d3a6f6e",donor_tree:"7a05d4113f8dd7f48d9f8ba1320eb9f502a63d23",donor_package:old.package,donor_Root_adoption:"45948c7e380ec6eb237e732da4d554afe6acb952",donor_actual_FULL_Root:"d48325d6e750540a47059cb497a0ac2a8afb503c",accepted_dependencies:13,target_closure:14,restoration_paths:35,compile_protections:36,official_protections:58};
 C.qualified_endpoints=api.endpoints;C.endpoints=api.endpoints.map(x=>x.slice(C.namespace.length+1));
 C.branch="research/41ada-"+C.slug+"-first-compile";C.workflow_path=".github/workflows/research-41ada-"+C.slug+"-first-compile.yml";
 C.staging="/tmp/p196_nine_alias_terminal_chain_0001_first_compile_staging";
 C.operations_status="PASS_NINE_ALIAS_TERMINAL_CHAIN_0001_HOSTED_FIRST_COMPILE_AND_OFFICIAL_PACKET";
 C.compile_status="PASS_NINE_ALIAS_TERMINAL_CHAIN_0001_FIRST_COMPILE_SOURCE";
 C.decoder_status="PASS_NINE_ALIAS_TERMINAL_CHAIN_0001_OWNED_COMPILE_AND_OFFICIAL_STDOUT_DECODER_SOURCE";
 C.decoder_function="decodeNineAliasTerminalChain0001OwnedCompileAndOfficialDiagnostics";
 C.protocol="p196-nine-alias-terminal-chain-0001-owned-original-compile-official-stdout-v1";
 const replacements=[
 [old.package,C.package],[old.parent_source_prefix,C.source_prefix],
 ["RollingPairResidueCollision0001",C.name],["rolling_pair_residue_collision_0001","nine_alias_terminal_chain_0001"],["rolling-pair-residue-collision-0001",C.slug],["ROLLING_PAIR_RESIDUE_COLLISION_0001","NINE_ALIAS_TERMINAL_CHAIN_0001"],["p196.rolling_pair_residue_collision.","p196.nine_alias_terminal_chain."],["p196.rolling_collision.","p196.nine_alias_terminal_chain."],["rolling_collision_current_accepted_dependencies","nine_alias_terminal_chain_current_accepted_dependencies"],
 [old.compile_preparation_commit,C.source_commit],[old.source_sha256,C.source.sha256],[old.source_git_blob,C.source.git_blob],
 [old.source_api_review_commit,C.peer_commit],[old.source_api_review_sha256,C.peer.sha256],
 ["8bf48b8e98dfc92382668d4678dcf97ffff74485",C.peer.git_blob],
 [old.Root_source_API_commit,C.Root_commit],[old.Root_source_api_review_sha256,C.Root.sha256],
 ["8865ece99f35a832f20ca4a0e0286c5bdbecfbc5",C.Root.git_blob],
 ["PASS_ROLLING16_SINGLE_ALIAS_NEGATIVE_CHAIN_SOURCE_API",C.source_API_status],
 ["PASS_ROLLING_PAIR_RESIDUE_COLLISION_SOURCE_API",C.Root_API_status]
 ];
 const map=x=>replacements.reduce((a,[before,after])=>a.split(before).join(after),x);
 function rename(x){if(typeof x==="string")return map(x);if(Array.isArray(x))return x.map(rename);if(x&&typeof x==="object")return Object.fromEntries(Object.entries(x).map(([k,v])=>[map(k),rename(v)]));return x;}
 function add(path,raw,existing=false,pin=null){files[path]={raw,pin:pin??H.pinText(raw),existing};return files[path].pin;}
 const json=(path,o)=>add(path,J(o)),alias=(path,o)=>add(path,o.raw,true,o.pin),desc=path=>({path,bytes:files[path].pin.bytes,sha256:files[path].pin.sha256});
 const dm=JSON.parse(i["expected/source_manifest.json"].raw);
 for(const row of dm.files)files["history/accepted_Collision_source/"+row.path]={pin:{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},existing:true};
 for(const[path,key]of [["source_manifest.json","expected/source_manifest.json"],["review_request.json","review_request.json"],["owned_decoder/review_request.json","owned_decoder/review_request.json"]])alias("history/accepted_Collision_source/"+path,i[key]);
 for(const[path,o]of Object.entries(i))alias("donor_inputs/"+path,o);
 for(const path of ["reference/current_custody_inventory.json","reference/native_cnf_verification.json","reference/native_cnf_canonical_summary.json"]){
  const row=dm.files.find(x=>x.path===path);if(!row)throw Error("Missing unchanged reference "+path);
  files[path]={pin:{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},existing:true};
 }
 alias("reference/accepted_Collision_FULL.json",i["reference/accepted_Collision_FULL.json"]);
 alias("accepted_imports.json",i["accepted_imports.json"]);
 alias("compile_source/"+C.name+".lean.txt",s.source);
 alias("compile_source/independent_source_API_review.json",root);
 alias("reference/current_Root_source_API_review.json",root);
 for(const[path,o]of Object.entries(s.parent_files))alias("prepared_source/"+path,o);
 const parents=Object.entries(s.parent_files).map(([path,o])=>({path,mode:"100644",type:"blob",...o.pin})).sort((a,b)=>a.path.localeCompare(b.path));
 json("history/parent_source_inventory.json",{schema:"p196-current-source-custody-inventory-v1",commit:C.source_commit,tree:C.source_tree,prefix:C.source_prefix,files:parents,file_count:parents.length,source_only:true,compiler_calls:0,old_source_API_checks_replayed:0});
 const si=rename(JSON.parse(i["reference/accepted_source_inventory.json"].raw));
 si.source_bytes=C.source.bytes;si.donor_source_inventory={commit:C.donor_commit,...i["reference/accepted_source_inventory.json"].pin};si.source_review_commit=C.peer_commit;si.Root_source_API_commit=C.Root_commit;
 json("reference/accepted_source_inventory.json",si);
 const inv=rename(JSON.parse(i["expected/import_inventory.json"].raw));inv.source_bytes=C.source.bytes;inv.source_inventory_sha256=files["reference/accepted_source_inventory.json"].pin.sha256;
 json("compile_source/harness/import_inventory.json",inv);
 const ep=rename(JSON.parse(i["expected/endpoint_plan.json"].raw));ep.source=C.source;ep.endpoint_count=C.endpoints.length;ep.endpoints=C.endpoints.map(name=>({name,qualified_name:C.namespace+"."+name,compiled:false,official_audited:false}));
 json("compile_source/harness/endpoint_plan.json",ep);
 const beforeReq=JSON.parse(i["expected/requirements.json"].raw),req=rename(beforeReq);
 const evidence=[["accepted_imports.json","accepted_imports.json"],["accepted_dependencies/accepted_source_inventory.json","reference/accepted_source_inventory.json"],["accepted_dependencies/native_cnf_verification.json","reference/native_cnf_verification.json"],["accepted_dependencies/native_cnf_canonical_summary.json","reference/native_cnf_canonical_summary.json"],["source_api_review.json","compile_source/independent_source_API_review.json"],["source_Root_API_review.json","reference/current_Root_source_API_review.json"],["reviewed_input/"+C.name+".lean.txt","compile_source/"+C.name+".lean.txt"]];
 const evidencePaths=Object.fromEntries(evidence.map(([rel,path])=>["/workspace/scratch/41adaf5a294f/"+C.runtime+"/"+rel,path]));
 req.destinations=req.destinations.map(row=>{const path=evidencePaths[row.path];if(!path)return row;const pin=files[path].pin;return {...row,sha256:pin.sha256,bytes:pin.bytes,content_key:pin.sha256};});
 const contents={};
 for(const row of req.destinations){
  const path=evidencePaths[row.path];
  if(path){const pin=files[path].pin;if(!contents[pin.sha256])contents[pin.sha256]={kind:"git_blob",repository:"taco-jpg/p196-algorithm",blob:pin.git_blob,bytes:pin.bytes,sha256:pin.sha256,origin:"EXACT_CURRENT_TERMINAL_CHAIN_SOURCE_API_OR_UNCHANGED_ACCEPTED_EVIDENCE",package_path:path};}
  else{if(!beforeReq.contents[row.content_key])throw Error("Missing unchanged locator "+row.path);contents[row.content_key]=clone(beforeReq.contents[row.content_key]);}
 }
 req.contents=contents;req.required_paths=req.destinations.length;req.distinct_payloads=Object.keys(contents).length;req.required_bytes=req.destinations.reduce((n,r)=>n+r.bytes,0);req.unique_bytes=Object.values(contents).reduce((n,r)=>n+r.bytes,0);
 req.source_API_roles_alias_one_exact_Root_record=true;
 json("requirements.json",req);
 const ex=rename(JSON.parse(i["expected/execution_inputs.json"].raw));ex.source_bytes=C.source.bytes;ex.import_inventory_sha256=files["compile_source/harness/import_inventory.json"].pin.sha256;ex.requirements_sha256=files["requirements.json"].pin.sha256;ex.protected_files=req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes}));
 json("compile_source/harness/execution_inputs.json",ex);
 const entries=Object.values(contents).filter(x=>x.kind==="git_blob").map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 const treeBytes=[];
 for(const row of entries){treeBytes.push(...H.utf8Bytes("100644 "+row.sha256+"\0"),...row.git_blob.match(/../g).map(x=>parseInt(x,16)));const supplier=Object.values(files).find(x=>x.pin.git_blob===row.git_blob&&x.raw!==undefined);files["checkout_payloads/"+row.sha256]=supplier?{...supplier}:{pin:{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},existing:true};}
 const checkout=H.sha1Bytes([...H.utf8Bytes("tree "+treeBytes.length+"\0"),...treeBytes]);
 const ix=rename(JSON.parse(i["checkout_payload_index.json"].raw));ix.git_tree=checkout;ix.origin_requirements=desc("requirements.json");ix.entries=entries;ix.entry_count=entries.length;ix.total_payload_bytes=entries.reduce((n,r)=>n+r.bytes,0);ix.maximum_payload_bytes=Math.max(...entries.map(r=>r.bytes));ix.direct_content_rows=entries.length;ix.direct_content_bytes=ix.total_payload_bytes;ix.requirements_sha256=files["requirements.json"].pin.sha256;
 json("checkout_payload_index.json",ix);
 const transport=rename(JSON.parse(i["checkout_transport_contract.json"].raw));transport.scope=C.name+" first strict compile, same-object kernel replay and fresh three-endpoint audit";transport.endpoint_count=3;transport.source_bytes=C.source.bytes;transport.checkout={relative_directory:"checkout_payloads",git_tree:checkout,unique_payloads:entries.length,total_payload_bytes:ix.total_payload_bytes,maximum_payload_bytes:ix.maximum_payload_bytes,index:desc("checkout_payload_index.json")};transport.donor={commit:C.donor_commit,requirements:i["expected/requirements.json"].pin,checkout:i["checkout_payload_index.json"].pin,accepted_pair_paths_unchanged:26,tool_paths_unchanged:2};transport.requirements={path:"requirements.json",...files["requirements.json"].pin};transport.source_API_alias_deduplication="Two protected paths intentionally share the same genuine independent Root SOURCE/API raw record; distinct content count and checkout count are reduced by one.";
 json("checkout_transport_contract.json",transport);
 const shape=rename(JSON.parse(i["expected/official_protection_shape.json"].raw));shape.original_fixed_files=ex.protected_files;shape.original_fixed_paths=ex.protected_files.map(r=>r.path);shape.original_fixed_count=ex.protected_files.length;shape.newly_bound_count=shape.newly_bound_paths.length;shape.expected_complete_count=shape.original_fixed_count+shape.newly_bound_count;
 json("expected_official_protection_shape.json",shape);
 const contracts=rename(JSON.parse(i["acceptance_contracts.json"].raw));contracts.source_api={required_status:C.source_API_status,required_subject_commit:C.source_commit,actual_review:desc("compile_source/independent_source_API_review.json"),required_fields:clone(api)};contracts.Root_source_api={accepted_commit:C.Root_commit,actual_review:desc("reference/current_Root_source_API_review.json"),required_fields:clone(api)};contracts.source_inventory=desc("reference/accepted_source_inventory.json");contracts.source_API_roles_alias_one_exact_Root_record=true;
 json("acceptance_contracts.json",contracts);
 const dep=rename(JSON.parse(i["dependency_binding.json"].raw));dep.source_bytes=C.source.bytes;dep.source_api_review=desc("compile_source/independent_source_API_review.json");dep.Root_source_api_review=desc("reference/current_Root_source_API_review.json");dep.original_source_inventory_sha256=files["reference/accepted_source_inventory.json"].pin.sha256;dep.runtime_inventory_sha256=files["compile_source/harness/import_inventory.json"].pin.sha256;dep.distinct_payloads=req.distinct_payloads;dep.source_API_roles_alias_one_exact_Root_record=true;
 json("dependency_binding.json",dep);
 C.checkout={count:entries.length,bytes:ix.total_payload_bytes,maximum:ix.maximum_payload_bytes,tree:checkout};C.distinct_payloads=req.distinct_payloads;C.parent_source_files=parents.length;
 return {files,config:C,replacements};
}
