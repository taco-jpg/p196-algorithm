function deriveCanonicalOptionPrograms(d,s,c,guardDelta,H){
 const clone=x=>JSON.parse(JSON.stringify(x)), j=x=>JSON.stringify(x,null,2)+"\n";
 const f=clone(s.files), programs={}, records=[],old=d.config;
 const changes=[
  [old.package,c.package,"current package"],[old.source_prefix,c.source_prefix,"exact source parent"],
  [old.runtime_root.replace("/workspace/scratch/41adaf5a294f/",""),c.runtime_root.replace("/workspace/scratch/41adaf5a294f/",""),"distinct runtime"],
  [old.staging_root,c.staging_root,"distinct staging"],[old.workflow_path,c.workflow_path,"new workflow path"],
  [old.branch,c.branch,"new push branch"],[old.branch.replace("research/","research-"),c.branch.replace("research/","research-"),"new concurrency"],
  ["p196-batch31-symbol-eight-parity-dfa-0001-materialization-repair1-","p196-batch31-symbol-eight-parity-dfa-0001-option-match-repair1-","new artifact name"],
  ["Batch31SymbolEightParityDFA0001 materialization repair1","Batch31SymbolEightParityDFA0001 Option-match repair1","workflow description"],
  [old.source_commit,c.source_commit,"current source commit"],
  [old.source_API.commit,c.source_API.commit,"current peer commit"],[old.Root_source_API.commit,c.Root_source_API.commit,"current Root commit"],
  ["p196-batch31-symbol-eight-parity-dfa-0001-first-compile",c.base_schema,"current protocol schema"],
  ["p196-batch31-symbol-eight-parity-dfa-0001-owned-original-compile-official-stdout-v1",c.protocol,"current diagnostic protocol"],
  ["decodeBatch31SymbolEightParityDFA0001OwnedCompileAndOfficialDiagnostics",c.decoder_function,"distinct decoder function"],
  ["PASS_BATCH31_SYMBOL_EIGHT_PARITY_DFA_0001_HOSTED_FIRST_COMPILE_AND_OFFICIAL_PACKET",c.operations_status,"current operations status"],
  ["PASS_BATCH31_SYMBOL_EIGHT_PARITY_DFA_0001_FIRST_COMPILE_SOURCE",c.compile_status,"current compile status"],
  ["PASS_BATCH31_SYMBOL_EIGHT_PARITY_DFA_0001_OWNED_COMPILE_AND_OFFICIAL_STDOUT_DECODER_SOURCE",c.decoder_status,"current decoder status"],
  [old.source_API.schema,c.source_API.schema,"current peer schema"],[old.Root_source_API.schema,c.Root_source_API.schema,"current Root schema"],
  [old.source_API.status,c.source_API.status,"current peer status"],[old.Root_source_API.status,c.Root_source_API.status,"current Root status"],
  ...[[old.source,c.source],[old.source_API,c.source_API],[old.Root_source_API,c.Root_source_API]].flatMap(([a,b])=>[
   [a.sha256,b.sha256,"current raw identity"],[a.git_blob,b.git_blob,"current Git identity"]]),
  ["12184","12060","current target size"]
 ].filter(([a,b])=>a!==b);
 const tx=raw=>changes.reduce((r,[a,b])=>r.split(a).join(b),raw);
 function apply(record,before,after,label,expected){
  if(before===after)return;
  const positions=[];let at=0;while((at=record.raw.indexOf(before,at))>=0){positions.push(at);at+=before.length;}
  if(expected!==undefined&&positions.length!==expected)throw Error("Exact token count "+record.path+" "+label+" "+positions.length+" != "+expected);
  if(!positions.length)return;
  record.operations.push({before,after,label,count:positions.length,positions});
  record.raw=record.raw.split(before).join(after);
 }
 function put(path,raw){f[path]={raw,pin:H.pinText(raw)};return f[path];}
 function patch(path,ops){const r=records.find(x=>x.path===path);if(!r)throw Error("Missing derivative "+path);for(const op of ops)apply(r,...op);programs[path]=put(path,r.raw);}
 const paths=["compile_source/harness/compile_new_module.py","restore_inputs.py","require_actual_dependencies.py","install_new_source.py","official/run_same_object.py","run_first_compile.py","print_retained_diagnostics.py","owned_decoder/decode_owned_original.js","workflow.yml.draft","official/replay_owned_module.py"];
 for(const path of paths){
  const src=d.files[path];if(typeof src?.raw!=="string")throw Error("Missing exact program body "+path);
  const r={path,donor:{commit:d.publication.commit,path:d.publication.prefix+"/"+path,...src.pin},before:clone(src.pin),raw:src.raw,operations:[]};
  if(path!=="official/replay_owned_module.py")for(const[a,b,label]of changes)apply(r,a,b,label);
  records.push(r);programs[path]=put(path,r.raw);
 }
 patch("require_actual_dependencies.py",[[tx(guardDelta.before),guardDelta.after,"Genuine current distinct source/API schemas and exact selectors",1]]);
 patch("compile_source/harness/compile_new_module.py",[
  [d.files["compile_source/harness/execution_inputs.json"].pin.sha256,f["compile_source/harness/execution_inputs.json"].pin.sha256,"operative execution-input digest",1]]);
 patch("restore_inputs.py",[
  [d.files["requirements.json"].pin.sha256,f["requirements.json"].pin.sha256,"strict current restoration contract",2],
  [d.files["checkout_payload_index.json"].pin.sha256,f["checkout_payload_index.json"].pin.sha256,"current checkout index",1],
  ["CHECKOUT_INDEX_BYTES = 6291","CHECKOUT_INDEX_BYTES = "+f["checkout_payload_index.json"].pin.bytes,"current index byte count",1],
  [d.plan.checkout_payload_tree,s.index.git_tree,"current checkout payload tree",1],
  ["== 2161133 and","== "+s.index.total_payload_bytes+" and","exact current payload total",1]]);
 const cc=JSON.parse(d.files["compile_source/first_compile_contract.json"].raw);
 function rebind(v,key=""){
  if(/^(donor$|donor_|accepted_donor$|prior_|historical_|old_|closed_)/.test(key))return clone(v);
  if(typeof v==="string")return tx(v);
  if(Array.isArray(v))return v.map(x=>rebind(x));
  if(v&&typeof v==="object"){
   const out=Object.fromEntries(Object.entries(v).map(([k,x])=>[k,rebind(x,k)]));
   for(const[a,b]of[[old.source,c.source],[old.source_API,c.source_API],[old.Root_source_API,c.Root_source_API]])if(v.sha256===a.sha256){if("bytes"in out)out.bytes=b.bytes;if("git_blob"in out)out.git_blob=b.git_blob;if("blob"in out)out.blob=b.git_blob;out.sha256=b.sha256;}
   return out;
  }
  return v;
 }
 const contract=rebind(cc);contract.source_bytes=c.source.bytes;contract.source_review_status=c.source_API.status;
 for(const[key,path]of[["harness_sha256","compile_source/harness/compile_new_module.py"],["execution_inputs_sha256","compile_source/harness/execution_inputs.json"],["inventory_sha256","compile_source/harness/import_inventory.json"],["endpoint_plan_sha256","compile_source/harness/endpoint_plan.json"],["requirements_sha256","requirements.json"],["accepted_import_receipt_sha256","accepted_imports.json"]])contract[key]=f[path].pin.sha256;
 put("compile_source/first_compile_contract.json",j(contract));
 patch("install_new_source.py",[[d.files["compile_source/first_compile_contract.json"].pin.sha256,f["compile_source/first_compile_contract.json"].pin.sha256,"current compile contract",1]]);
 patch("run_first_compile.py",[
  ["PARENT_SOURCE_COUNT = int('22')","PARENT_SOURCE_COUNT = int('13')","exact current source-parent files",1],
  [d.files["plan.json"].pin.sha256,"__CURRENT_OPTION_REPAIR_PLAN_SHA256__","prospective final plan token",1]]);
 for(const r of records){
  let backward=r.raw;
  for(let k=r.operations.length-1;k>=0;k--){const o=r.operations[k];for(let i=o.positions.length-1;i>=0;i--){const at=o.positions[i]+i*(o.after.length-o.before.length);if(backward.slice(at,at+o.after.length)!==o.after)throw Error("Inverse span "+r.path);backward=backward.slice(0,at)+o.before+backward.slice(at+o.after.length);}}
  if(backward!==d.files[r.path].raw)throw Error("Inverse reconstruction "+r.path);
  r.current=clone(f[r.path].pin);r.operation_count=r.operations.length;r.substitution_count=r.operations.reduce((n,o)=>n+o.count,0);r.inverse_exact=true;r.subject_evaluated=false;delete r.raw;
 }
 return {files:f,cfg:clone(c),counts:clone(s.counts),programs,records,compile_contract:contract,common_changes:changes,metadata_only:true,subject_calls:0,plan_binding_pending:true};
}
return deriveCanonicalOptionPrograms;