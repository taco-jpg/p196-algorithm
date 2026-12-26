function review195MetadataCustody(H,m,a,meta,controller,authorIndex,packet){
 const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
 const eq=(x,y)=>canon(x)===canon(y),checks=[],ck=(ok,name)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);},pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 ck(eq(m.recent_originals,a.original_objects)&&eq(m.original_objects.slice(40),a.original_objects),"exact65_append");
 ck(eq(m.recent_originals_api,H.pin(JSON.stringify(a,null,2)+"\n")),"recent_API_pin");
 ck(eq(m.recent_metadata_bindings,a.metadata_bindings)&&eq(m.stage_needs.recent_metadata_bindings,a.metadata_bindings),"all18_binding_maps");
 const metadataByName=meta,objects=[],publicationRows=[];
 for(const [batchName,expectedCount]of Object.entries({native7:5,std58:58,phase27:1,global96:1})){
  const batch=a.batches[batchName],result=meta[batch.result_file].value,auth=meta[batch.authentication_file].value,manifest=meta[batch.manifest_file].value;
  const publicationFile=Object.keys(a.metadata_bindings).find(n=>eq(a.metadata_bindings[n],batch.custody.publication)),publication=meta[publicationFile].value;
  ck(batch.modules.length===expectedCount,"batch_scope_"+batchName);
  ck(eq(batch.original_result,meta[batch.result_file].pin),"result_binding_"+batchName);
  ck(eq(batch.custody.authentication,meta[batch.authentication_file].pin),"auth_binding_"+batchName);
  ck(eq(batch.custody.manifest,meta[batch.manifest_file].pin),"manifest_binding_"+batchName);
  ck(batch.custody.commit===publication.commit&&batch.custody.tree===publication.tree,"published_commit_tree_"+batchName);
  ck(batch.custody.prefix===manifest.owned_prefix,"owned_prefix_"+batchName);
  ck(publication.canonical_acceptance===false,"no_canonical_"+batchName);
  for(const module of batch.modules){
   const row=a.original_objects.find(x=>x.module===module),original=result.subjects.find(x=>x.module===module);
   for(const [k,l]of [["source","source"],["object","object"],["original_execution","execution"],["printed_axioms","axioms"],["original_status","status"],["source_changed","source_changed"]])ck(eq(row[k],original[l]),"full_original_"+k+"_"+module);
   ck(eq(row.original_result,batch.original_result),"row_result_"+module);
   const relative=row.transport.retained_path.slice(batch.custody.prefix.length+1);
   ck(!relative.split("/").includes("..")&&!relative.startsWith("/"),"safe_relative_"+module);
   const leaf=manifest.files.find(f=>f.path===relative);
   ck(!!leaf&&eq(pin(leaf),row.transport.pin),"exact_transport_leaf_"+module);
   ck(row.transport.retained_commit===batch.custody.commit,"transport_commit_"+module);
   if(batchName==="native7"){
    const r=auth.records.find(x=>x.module===module);
    for(const[k,l]of [["source","source"],["object","object"],["original_execution","original_execution"],["printed_axioms","axioms"]])ck(eq(row[k],r[l]),"native7_auth_"+k+"_"+module);
    ck(eq(row.transport.pin,pin(r.gzip))&&r.gzip.path===relative,"native7_gzip_"+module);
   }else if(batchName==="std58"){
    const r=meta[batch.object_inventory_file].value.records.find(x=>x.module===module);
    for(const[k,l]of [["source","source"],["object","object"],["original_execution","original_execution"],["printed_axioms","axioms"],["qualification","qualification"]])ck(eq(row[k],r[l]),"local_inventory_"+k+"_"+module);
    ck(eq(row.transport.pin,pin(r.transport)),"local_gzip_"+module);
    ck(row.official_hosted_acceptance===false&&r.official_hosted_acceptance===false&&publication.official_hosted_acceptance===false,"local_no_promotion_"+module);
   }else if(batchName==="phase27"){
    const r=meta[batch.independent_raw_review_file].value;
    for(const[k,l]of [["source","source"],["object","original_object"],["original_execution","original_execution"],["printed_axioms","original_axioms"],["qualification","qualification"]])ck(eq(row[k],r[l]),"phase27_raw_review_"+k);
    ck(eq(row.transport.pin,r.committed_raw_locator.pin)&&row.transport.retained_path===r.committed_raw_locator.path&&row.transport.retained_commit===r.committed_raw_locator.commit,"phase27_raw_locator");
    ck(eq(r.permanent_manifest,batch.custody.manifest)&&eq(r.original_publication_receipt,batch.custody.publication),"phase27_permanent_links");
   }else{
    const r=auth.original_subjects.find(x=>x.module===module),compressed=auth.compressed_objects.find(x=>x.module===module);
    for(const[k,l]of [["source","source"],["object","object_identity"],["original_execution","execution"],["printed_axioms","axioms"]])ck(eq(row[k],r[l]),"global96_auth_"+k);
    ck(eq(row.transport.pin,compressed.gzip)&&eq(row.object,compressed.original_object_identity),"global96_compressed_identity");
    ck(compressed.raw_decode==="PENDING_REQUIRED_BEFORE_INSTALLATION","global96_raw_pending");
   }
   ck(row.new_compile_requested===false&&row.proof_replay_requested===false,"no_recompile_"+module);
   objects.push({module,batch:batchName,full_record:row,transport_leaf:leaf});
  }
  publicationRows.push({batch:batchName,custody:batch.custody,publication_pin:meta[publicationFile].pin,publication_status:publication.status});
 }
 ck(a.original_objects.filter(r=>r.source_changed===true).length===55&&a.original_source_changes_before_first_invocation===55,"55_pre_invocation_source_changes_preserved");
 const s=controller.text,match=s.match(/SUBJECTS = \(\n([\s\S]*?)\n\)/);
 ck(!!match,"controller_subject_literal");
 const subjects=[...match[1].matchAll(/\("([^"]+)", "([0-9a-f]{40})"\)/g)].map(x=>({module:x[1],git_blob:x[2]}));
 ck(eq(subjects,m.subjects.map(x=>({module:x.module,git_blob:x.source.git_blob}))),"controller_exact195_sources");
 for(const x of m.subjects)ck(x.status===(x.prior_status==="UNKNOWN"?"SOURCE_REVIEWED_PRIOR_NATIVE103_OUTCOME_UNKNOWN":"SOURCE_REVIEWED_NOT_INVOKED"),"explicit_current_status_"+x.module);
 for(const x of m.source_reviews)ck(Object.keys(x).sort().join(",")==="bytes,git_blob,sha256","flat_source_review_"+x.git_blob);
 const files=packet["MANIFEST.json"].value.entries,withoutSelf=authorIndex.value.entries.filter(x=>x.path!=="MANIFEST.json");
 ck(eq(files,withoutSelf),"coherent51_siblings_plus_manifest");
 ck(m.source_reviews.every(p=>withoutSelf.some(e=>e.path.startsWith("source-reviews/")&&eq(pin(e),p))),"20_review_files_bound");
 ck(s.includes('for index, review in enumerate(manifest["source_reviews"]):')||s.includes('for i, review in enumerate(manifest["source_reviews"]):')||s.includes('for review in manifest["source_reviews"]:'),"source_review_loader_present");
 return {schema:"p196-native195-restoration-independent-custody-v1",checks,passed:checks.length,failed:0,full_recent_records:objects,published_custody:publicationRows,
  qualification:"Metadata-only comparison to exact already-retained results/authentication/manifests/publications. No original byte transport, payload decode, archive opening, proof or controller invocation. Two source-review files are retained Markdown bytes despite historical .json logical labels; their pins stay exact."};
}