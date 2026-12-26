function simulateNative15Preparation(H,files,input,oldSpec,sourceSpec,originalContextReportRaw,sourceValidationReport){
 const cache=new Map();
 const P=raw=>{if(cache.has(raw))return cache.get(raw);const bytes=H.utf8(raw),pin={bytes:bytes.length,sha256:H.sha256(bytes),git_blob:H.gitBlob(bytes)};cache.set(raw,pin);return pin;};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const need=(ok,why)=>{if(!ok)throw Error(why);};
 const serialize=x=>JSON.stringify(x,null,2)+"\n";
 const shape=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 const publicPin=p=>({bytes:p.bytes,sha256:p.sha256});
 const staged=new Map(),body={};
 function installText(path,raw){need(!staged.has(path),"Duplicate prepared file "+path);body[path]=raw;staged.set(path,publicPin(P(raw)));}
 function installPinnedOriginal(path,pin){need(!staged.has(path),"Duplicate old prepared material "+path);staged.set(path,publicPin(pin));}
 need(input.scope.new_module_count===15&&input.scope.new_endpoint_count===19&&input.scope.new_native_processes===45&&input.scope.old_module_count===43&&input.scope.old_native_processes===0&&input.scope.project_import_closure_count===58,"Exact frozen scope");
 need(P(originalContextReportRaw).git_blob==="5524e3518cf1b9807d3a5ac1f2e0064fe94c2ad0"
      && P(originalContextReportRaw).sha256==="28071aefa676a057940f833d7300dc487ed13fc423c8503705bc92cda1abcf9c"
      && P(originalContextReportRaw).bytes===215789,"Exact actual1652 report body required");
 const originalContextReport=JSON.parse(originalContextReportRaw);
 need(/^PASS/.test(originalContextReport.status)&&originalContextReport.check_count===1652
      && originalContextReport.checks.length===1652,"Require actual original context validation report");
 need(originalContextReport.semantic_old_count===43&&originalContextReport.object_bodies_read_by_author===0&&originalContextReport.old_native_processes===0,"Exact original validation scope");
 need(sourceValidationReport.status==="PASS_EXACT_CURRENT_SOURCE_REVIEW_BINDINGS"&&sourceValidationReport.modules===15&&sourceValidationReport.full_endpoints===19&&sourceValidationReport.independent_reviews===18,"Require actual full source-authority validation");
 need(same(oldSpec.dependencies,input.dependencies),"Exact43 dependency map");
 const groups=oldSpec.groups.map(group=>({
   id:group.id,original_module_count:group.original_module_order.length,
   original_endpoint_count:group.original_endpoint_counts.reduce((a,b)=>a+b,0),
   original_dependency_count:group.original_old_count,original_accepted_count:group.original_accepted_count,
   original_native_processes:group.original_native_processes,selected_current_modules:group.selected_current_modules,current_old_native_processes:0
 }));
 need(same(groups,originalContextReport.original_context_groups),"Original-context program and deterministic projection agree");
 const contextReceipt={schema:"p196-r91-exact-43-accepted-original-contexts-v1",
   status:"EXACT_ROOT_ACCEPTED_ORIGINAL_CONTEXTS_VALIDATED_NO_NATIVE",
   semantic_old_modules:oldSpec.semantic_order,semantic_old_count:43,original_context_groups:groups,
   validation_only_source_modules:oldSpec.validation_only_source_modules,
   dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0,native_processes:0
 };
 const copied=[];
 for(const name of oldSpec.semantic_order){
   const expected=oldSpec.materials[name].material;
   for(const suffix of[".lean",".olean",".trace"]){
     if(!expected[suffix])continue;
     const p=shape(expected[suffix]);
     need(p.bytes>0&&p.bytes<=32*1024*1024&&/^[a-f0-9]{40}$/.test(p.git_blob),"Original material descriptor");
     copied.push({module:name,suffix,...p});
     installPinnedOriginal("work/"+name.replaceAll(".","/")+suffix,p);
   }
 }
 need(copied.length===91,"Exactly43 sources/43 objects/5 traces");
 const copyReceipt={schema:"p196-r91-43-accepted-import-copy-receipt-v1",
   status:"EXACT_43_ROOT_ACCEPTED_GIT_IMPORTS_COPIED_NO_NATIVE",contexts:contextReceipt,files:copied,
   dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0,native_processes:0
 };
 const sourceReceipt={schema:"p196-r91-fifteen-current-source-review-bindings-v1",
   status:"ALL_15_CURRENT_SOURCES_19_FULL_AUDITS_AND_18_REVIEW_RECORDS_VALIDATED_NO_NATIVE",
   module_count:15,full_endpoint_count:19,independent_review_record_count:18,
   modules:sourceSpec.modules.map((item,i)=>({module:item.module,source:item.source,audit:item.audit,packet:item.packet,
      review_blobs:item.reviews.map(r=>r.pin.git_blob),full_endpoint_count:sourceSpec.endpoint_counts[i]})),
   native_processes:0,dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0
 };
 for(const path of["whole_parent_fifteen_gate.py","successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","accepted_context_binding.py","source_authority_binding.py"])installText(path,files[path]);
 for(const row of input.modules){
   const short=row.module.split(".").pop(),source=files["sources/"+short+".lean.txt"],audit=files[row.audit_path];
   need(P(source).bytes===row.source_bytes&&P(source).sha256===row.source_sha256,"Exact staged new source");
   need(P(audit).bytes===row.audit_bytes&&P(audit).sha256===row.audit_sha256,"Exact staged full audit");
   installText("work/"+row.module.replaceAll(".","/")+".lean",source);installText(row.audit_path,audit);
 }
 const required=new Set(["SOURCE_AUTHORITIES.json"]);
 for(const item of sourceSpec.modules){required.add(item.packet_file);required.add(item.metadata_file);for(const r of item.reviews)required.add(r.file);}
 for(const path of [...required].sort())installText("provenance/"+path,files[path]);
 for(const path of Object.keys(oldSpec.evidence).sort())installText("provenance/"+path,files[path]);
 for(const path of["input.json","ACCEPTED_CONTEXTS.json"])installText("provenance/"+path,files[path]);
 installText("provenance/ACCEPTED_CONTEXT_VALIDATION.json",serialize(contextReceipt));
 installText("provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json",serialize(copyReceipt));
 installText("provenance/SOURCE_VALIDATION.json",serialize(sourceReceipt));
 const pathCompare=(a,b)=>{const aa=a.split("/"),bb=b.split("/");for(let i=0;i<Math.min(aa.length,bb.length);i++){if(aa[i]!==bb[i])return aa[i]<bb[i]?-1:1;}return aa.length-bb.length;};
 const pins=Object.fromEntries([...staged.keys()].sort(pathCompare).map(p=>[p,staged.get(p)]));
 const control={schema:"p196-r91-q5-whole-parent-fifteen-control-v1",status:input.status,
   modules:input.modules,dependencies:input.dependencies,accepted_imports:input.accepted_imports,source_authorities:input.source_authorities,
   toolchain:input.toolchain,checker_commit:input.checker_commit,runtime:input.runtime,source_origins:input.source_origins,
   dependency_compilations:0,dependency_replays:0,files:pins};
 const raw=serialize(control);
 need(!raw.includes("PENDING"),"No unresolved control field");
 need(Object.keys(pins).filter(p=>p.endsWith(".olean")).length===43,"Only43 original objects before native");
 need(Object.keys(pins).filter(p=>p.startsWith("work/")&&p.endsWith(".lean")).length===58,"Complete source closure");
 return{control,raw,pin:P(raw),files:pins,text_bodies:body,
   expected_receipts:{context:contextReceipt,copies:copyReceipt,sources:sourceReceipt},
   simulation:{method:"Pure JavaScript deterministic preparation projection",
      actual_old_binary_bodies_read:false,original_binary_pins_from_existing_root_accepted_contexts:true,
      actual_hosted_preparer_must_fetch_and_hash_all91_materials:true,
      Python_executed:false,Lean_executed:false,provider_original_acquisitions:0,ref_mutations:0}};
}