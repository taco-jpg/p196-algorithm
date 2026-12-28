function prepareCanonicalOptionInputs(d,c,inputs,parent,H,T){
 const clone=x=>JSON.parse(JSON.stringify(x)),j=x=>JSON.stringify(x,null,2)+"\n",f={};
 const old=d.config,aliases=[],pinChanges=[{before:old.source,after:c.source},{before:old.source_API,after:c.source_API},{before:old.Root_source_API,after:c.Root_source_API}];
 const textChanges=[
  [old.package,c.package],[old.source_prefix,c.source_prefix],[old.runtime_root,c.runtime_root],[old.staging_root,c.staging_root],
  [old.branch,c.branch],[old.workflow_path,c.workflow_path],[old.source_commit,c.source_commit],
  [old.source_API.commit,c.source_API.commit],[old.Root_source_API.commit,c.Root_source_API.commit],
  ["p196-batch31-symbol-eight-parity-dfa-0001-first-compile",c.base_schema],
  ["p196-batch31-symbol-eight-parity-dfa-0001-owned-original-compile-official-stdout-v1",c.protocol],
  ["decodeBatch31SymbolEightParityDFA0001OwnedCompileAndOfficialDiagnostics",c.decoder_function],
  ["PASS_BATCH31_SYMBOL_EIGHT_PARITY_DFA_0001_HOSTED_FIRST_COMPILE_AND_OFFICIAL_PACKET",c.operations_status],
  ["PASS_BATCH31_SYMBOL_EIGHT_PARITY_DFA_0001_FIRST_COMPILE_SOURCE",c.compile_status],
  ["PASS_BATCH31_SYMBOL_EIGHT_PARITY_DFA_0001_OWNED_COMPILE_AND_OFFICIAL_STDOUT_DECODER_SOURCE",c.decoder_status],
  ...pinChanges.flatMap(x=>[[x.before.sha256,x.after.sha256],[x.before.git_blob,x.after.git_blob]])
 ];
 const tx=s=>textChanges.reduce((v,[a,b])=>v.split(a).join(b),s);
 const rebind=(v,key="")=>{
  if(/^(donor$|donor_|accepted_donor$|prior_|historical_|old_|closed_)/.test(key))return clone(v);
  if(typeof v==="string")return tx(v);
  if(Array.isArray(v))return v.map(x=>rebind(x));
  if(v&&typeof v==="object"){
   const out=Object.fromEntries(Object.entries(v).map(([k,x])=>[tx(k),rebind(x,k)]));
   const pc=pinChanges.find(x=>v.sha256===x.before.sha256);
   if(pc){if("bytes"in out)out.bytes=pc.after.bytes;if("git_blob"in out)out.git_blob=pc.after.git_blob;if("blob"in out)out.blob=pc.after.git_blob;out.sha256=pc.after.sha256;}
   return out;
  }
  return v;
 };
 const put=(path,raw)=>f[path]={raw,pin:H.pinText(raw)};
 const json=(path,v)=>put(path,j(v));
 const alias=(path,row)=>{f[path]={raw:typeof row.raw==="string"?row.raw:null,pin:clone(row.pin||row)};aliases.push({path,...f[path].pin});};
 const data=p=>JSON.parse(d.files[p].raw),desc=p=>({path:p,...f[p].pin}),readDesc=p=>({path:p,bytes:f[p].pin.bytes,sha256:f[p].pin.sha256});
 for(const p of ["accepted_imports.json","compile_source/harness/import_inventory.json","reference/accepted_source_inventory.json","reference/current_custody_inventory.json","reference/native_cnf_verification.json","reference/native_cnf_canonical_summary.json","reference/accepted_generic_length_FULL.json","reference/accepted_parity_FULL.json","reference/accepted_packing_FULL.json","download_bootstrap_artifacts.py","restore_runtime_portable.py","helpers/download_bootstrap_artifacts.py","helpers/restore_runtime_portable.py"]){
  if(!d.files[p])throw Error("Missing accepted donor alias "+p);alias(p,d.files[p]);
 }
 put("compile_source/Batch31SymbolEightParityDFA0001.lean.txt",inputs.source.raw);
 put("source/Batch31SymbolEightParityDFA0001.lean",inputs.source.raw);
 for(const path of ["compile_source/independent_source_API_review.json","reference/current_independent_source_API_review.json"])put(path,inputs.peer.raw);
 for(const path of ["reference/current_Root_source_API_review.json","reference/current_Root_source_API_adoption.json"])put(path,inputs.Root.raw);
 for(const row of parent.files)alias("prepared_source/"+row.path,{pin:{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},raw:null});
 const parentInventory={schema:"p196.canonical_option_match_repair1.exact_parent_source_inventory.v1",commit:parent.commit,source_commit:parent.commit,tree:parent.tree,owned_tree:parent.owned_tree,prefix:parent.prefix,source_file_count:parent.files.length,files:clone(parent.files),Root_readback_adopted:true,source_predicate_calls:0};
 json("history/parent_source_inventory.json",parentInventory);
 const requirements=rebind(data("requirements.json"));
 requirements.compile_preparation_commit=c.source_commit;requirements.source_API_roles_alias_one_exact_Root_record=false;
 requirements.required_paths=requirements.destinations.length;requirements.distinct_payloads=Object.keys(requirements.contents).length;
 requirements.required_bytes=requirements.destinations.reduce((n,x)=>n+x.bytes,0);
 requirements.unique_bytes=Object.values(requirements.contents).reduce((n,x)=>n+x.bytes,0);
 requirements.new_runtime_destination=c.runtime_root;
 json("requirements.json",requirements);
 const execution=rebind(data("compile_source/harness/execution_inputs.json"));
 execution.source_bytes=c.source.bytes;execution.source_sha256=c.source.sha256;execution.requirements_sha256=f["requirements.json"].pin.sha256;
 execution.import_inventory_sha256=f["compile_source/harness/import_inventory.json"].pin.sha256;
 execution.protected_files=requirements.destinations.map(({path,bytes,sha256})=>({path,bytes,sha256}));
 json("compile_source/harness/execution_inputs.json",execution);
 const endpoint=rebind(data("compile_source/harness/endpoint_plan.json"));json("compile_source/harness/endpoint_plan.json",endpoint);
 const index=rebind(data("checkout_payload_index.json"));
 index.origin_requirements=clone(f["requirements.json"].pin);index.requirements_sha256=f["requirements.json"].pin.sha256;
 index.entries=Object.entries(requirements.contents).filter(([,v])=>v.kind==="git_blob").map(([sha256,v])=>({sha256,git_blob:v.blob,bytes:v.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 index.entry_count=index.entries.length;index.total_payload_bytes=index.entries.reduce((n,x)=>n+x.bytes,0);index.maximum_payload_bytes=Math.max(...index.entries.map(x=>x.bytes));
 index.direct_content_rows=index.entries.length;index.direct_content_bytes=index.total_payload_bytes;
 index.git_tree=T(index.entries.map(x=>({path:x.sha256,mode:"100644",git_blob:x.git_blob})),H).tree;
 json("checkout_payload_index.json",index);
 const rawByGit={};for(const row of Object.values(d.files)){if(typeof row.raw==="string")rawByGit[row.pin.git_blob]=row.raw;}
 for(const x of [inputs.source,inputs.peer,inputs.Root])rawByGit[x.pin.git_blob]=x.raw;
 for(const row of index.entries){const known=Object.values(d.files).find(x=>x.pin.git_blob===row.git_blob);if(!known&&!rawByGit[row.git_blob])throw Error("Unexplained new checkout body");
  alias("checkout_payloads/"+row.sha256,{pin:{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},raw:rawByGit[row.git_blob]??null});}
 const checkout=rebind(data("checkout_transport_contract.json"));
 Object.assign(checkout.checkout,{git_tree:index.git_tree,unique_payloads:index.entry_count,total_payload_bytes:index.total_payload_bytes,maximum_payload_bytes:index.maximum_payload_bytes,index:desc("checkout_payload_index.json")});
 checkout.requirements=readDesc("requirements.json");checkout.source_bytes=c.source.bytes;
 checkout.current_records.paths=requirements.required_paths;checkout.current_records.payloads=requirements.required_paths;
 checkout.current_records.payloads_definition="Restoration destination occurrences; distinct payloads are independently recorded in requirements.";
 json("checkout_transport_contract.json",checkout);
 const protection=rebind(data("expected_official_protection_shape.json"));
 protection.original_fixed_files=clone(execution.protected_files);protection.original_fixed_paths=execution.protected_files.map(x=>x.path);
 protection.original_fixed_count=protection.original_fixed_files.length;protection.expected_complete_count=protection.original_fixed_count+protection.newly_bound_paths.length;
 json("expected_official_protection_shape.json",protection);
 const publication={commit:c.source_commit,tree:c.source_tree,owned_tree:parent.owned_tree,prefix:c.source_prefix,source_path:c.source_prefix+"/Batch31SymbolEightParityDFA0001.lean",source:clone(c.source),source_bundle_files:parent.files.length,peer_commit:c.source_API.commit,Root_commit:c.Root_source_API.commit};
 const contracts=rebind(data("acceptance_contracts.json"));
 contracts.source_api={required_status:c.source_API.status,required_subject_commit:c.source_commit,actual_review:readDesc("compile_source/independent_source_API_review.json"),required_fields:clone(c.current_source_API_selectors)};
 contracts.Root_source_api={accepted_commit:c.Root_source_API.commit,actual_review:readDesc("reference/current_Root_source_API_review.json"),required_fields:clone(c.current_Root_API_selectors)};
 contracts.current_publication=clone(publication);contracts.source_API_roles_alias_one_exact_Root_record=false;
 contracts.source_API_alias_interpretation="The independent current Option-match source/API review and genuine Root adoption are distinct exact records; each authority is counted once.";
 json("acceptance_contracts.json",contracts);
 const binding=rebind(data("dependency_binding.json"));
 binding.source_commit=c.source_commit;binding.source_bytes=c.source.bytes;binding.source_api_review=readDesc("compile_source/independent_source_API_review.json");
 binding.Root_source_api_review=readDesc("reference/current_Root_source_API_review.json");binding.Root_source_API_commit=c.Root_source_API.commit;
 binding.current_publication=clone(publication);binding.protected_paths=requirements.required_paths;binding.distinct_payloads=requirements.distinct_payloads;
 json("dependency_binding.json",binding);
 const counts={accepted_dependencies:16,target_closure:17,physical_import_paths:32,restoration_paths:requirements.required_paths,distinct_payloads:requirements.distinct_payloads,compile_protections:requirements.required_paths+1,official_protections:protection.expected_complete_count,checkout_payloads:index.entry_count,checkout_total_bytes:index.total_payload_bytes,checkout_maximum_bytes:index.maximum_payload_bytes,source_parent_files:13,endpoints:6,diagnostic_roles:37,dispatch_fields:27};
 if(counts.restoration_paths!==44||counts.distinct_payloads!==44||counts.checkout_payloads!==29||counts.official_protections!==67)throw Error("Current computed cardinality mismatch");
 return {files:f,cfg:clone(c),counts,requirements,execution,index,contracts,binding,publication,parentInventory,protection,aliases,metadata_only:true,subject_calls:0};
}
return prepareCanonicalOptionInputs;