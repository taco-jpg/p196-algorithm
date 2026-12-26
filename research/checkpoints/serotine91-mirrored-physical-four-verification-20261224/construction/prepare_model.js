function suffixThreePreparationModel(payload) {
  const P=pinText,J=value=>JSON.stringify(value,null,2)+"\n";
  const spec=JSON.parse(payload["input.json"]),authority=JSON.parse(payload["SOURCE_AUTHORITIES.json"]);
  const old=JSON.parse(payload["ACCEPTED_CONTEXTS.json"]),prefix=JSON.parse(payload["ACCEPTED_PREFIX.json"]);
  const projection=JSON.parse(payload["PREPARATION_PROJECTION.json"]),staged={},bodies={};
  const add=(path,raw)=>{if(path in staged)throw Error("Duplicate prepared member "+path);const p=P(raw);staged[path]={bytes:p.bytes,sha256:p.sha256};bodies[path]=raw;};
  for(const name of ["physical_four_gate.py","successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","accepted_context_binding.py","source_authority_binding.py","physical4_prefix_binding.py"])add(name,payload[name]);
  for(const name of old.semantic_order)for(const suffix of [".lean",".olean",".trace"]){
    const descriptor=old.materials[name].material[suffix];if(!descriptor)continue;
    staged["work/"+name.replaceAll(".","/")+suffix]={bytes:descriptor.bytes,sha256:descriptor.sha256};
  }
  for(const item of prefix.modules)for(const suffix of [".lean",".olean"]){
    const d=item.material[suffix],path="work/"+item.module.replaceAll(".","/")+suffix;
    if(path in staged)throw Error("Prefix duplicated existing material "+path);
    staged[path]={bytes:d.bytes,sha256:d.sha256};
  }
  for(const row of spec.modules){
    const short=row.module.split(".").at(-1);add("work/"+row.module.replaceAll(".","/")+".lean",payload["sources/"+short+".lean.txt"]);add(row.audit_path,payload[row.audit_path]);
  }
  const required=new Set(["SOURCE_AUTHORITIES.json"]);
  for(const item of authority.modules){for(const name of [item.packet_file,item.source_file,item.audit_file,item.metadata_file])required.add(name);for(const review of item.reviews)required.add(review.file);}
  for(const name of [...required].sort())if(!name.startsWith("sources/")&&!name.startsWith("audits/"))add("provenance/"+name,payload[name]);
  for(const name of Object.keys(old.evidence).sort())add("provenance/"+name,payload[name]);
  const prefixFiles=new Set([...Object.keys(prefix.evidence),prefix.root_admission.file]);
  for(const name of [...prefixFiles].sort())add("provenance/"+name,payload[name]);
  for(const name of ["input.json","ACCEPTED_CONTEXTS.json","ACCEPTED_PREFIX.json"])add("provenance/"+name,payload[name]);
  const sourceReceipt={schema:"p196-r91-physical-four-suffix-three-source-review-bindings-v1",status:"ALL_3_CURRENT_SOURCES_6_FULL_AUDITS_AND_3_REVIEW_RECORDS_VALIDATED_NO_NATIVE",module_count:3,full_endpoint_count:6,independent_review_record_count:3,modules:authority.modules.map((item,index)=>({module:item.module,source:item.source,audit:item.audit,packet:item.packet,review_blobs:item.reviews.map(r=>r.pin.git_blob),full_endpoint_count:authority.endpoint_counts[index]})),native_processes:0,dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0};
  add("provenance/ACCEPTED_CONTEXT_VALIDATION.json",J(projection.accepted_context_receipt));
  add("provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json",J(projection.copy_receipt_projection));
  add("provenance/PHYSICAL4_PREFIX_VALIDATION.json",J(projection.prefix_validation));
  add("provenance/PHYSICAL4_PREFIX_COPY_RECEIPT.json",J(projection.prefix_copy));
  add("provenance/SOURCE_VALIDATION.json",J(sourceReceipt));
  function componentCompare(left,right){const a=left.split("/"),b=right.split("/");for(let i=0;i<Math.min(a.length,b.length);i++){if(a[i]!==b[i])return a[i]<b[i]?-1:1;}return a.length-b.length;}
  const orderedFiles=Object.fromEntries(Object.keys(staged).sort(componentCompare).map(path=>[path,staged[path]]));
  const control={schema:"p196-r91-physical-four-suffix-three-control-v1",status:spec.status,modules:spec.modules,dependencies:spec.dependencies,accepted_imports:spec.accepted_imports,source_authorities:spec.source_authorities,accepted_prefix:spec.accepted_prefix,toolchain:spec.toolchain,checker_commit:spec.checker_commit,runtime:spec.runtime,source_origins:spec.source_origins,dependency_compilations:0,dependency_replays:0,files:orderedFiles};
  return{control,raw:J(control),source_receipt:sourceReceipt,staged:orderedFiles,bodies,accepted_context_receipt:projection.accepted_context_receipt,copy_receipt_projection:projection.copy_receipt_projection,prefix_validation:projection.prefix_validation,prefix_copy:projection.prefix_copy};
}
