function checkWidthElevenBinding(D,coreFiles,boundFiles,manifest,H){
 const checks=[],ck=(name,ok)=>{checks.push({name,passed:!!ok});if(!ok)throw Error(name);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("actual immutable source core",D.source_core.commit==="8f2b7d70f69f121103d8f86e9b48d3fa7d4d803b"&&D.source_core.tree==="e6be9ca5b5d7877df996d507737d76e4f8b43052"&&D.source_core.parent==="c5ca3f07fbd75efca60af23682d8953d797fdcba");
 ck("two documentary changes only",D.file_frames.length===2&&eq(D.file_frames.map(x=>[x.path,x.key]),[["REVIEW_CONTRACT.json","reviewed_source_commit"],["READINESS.json","source_commit"]]));
 for(const f of D.file_frames){
  ck("complete before binding pin "+f.path,eq(H(coreFiles[f.path]),f.before_pin));
  const v=JSON.parse(coreFiles[f.path]);ck("unbound original field "+f.path,v[f.key]===f.before_value&&f.before_value===null&&f.after_value===D.source_core.commit);v[f.key]=f.after_value;
  ck("single-field exact bound file "+f.path,JSON.stringify(v,null,2)+"\n"===boundFiles[f.path]&&eq(H(boundFiles[f.path]),f.after_pin));
 }
 ck("eighteen inherited core leaves",D.unchanged_core_paths.length===18);
 for(const p of D.unchanged_core_paths)ck("literal bound core leaf "+p,coreFiles[p]===boundFiles[p]);
 ck("all twenty bound manifest roles",manifest.files.length===20&&eq(manifest.source_core,D.source_core)&&manifest.executable_changes.length===0);
 for(const r of manifest.files)ck("bound manifest whole leaf "+r.path,eq(H(boundFiles[r.path]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
 ck("unarmed plan remains exact",JSON.parse(boundFiles["RECEIVE_PLAN.json"]).status==="PREPARED_DATA_ONLY_UNARMED"&&boundFiles["RECEIVE_PLAN.json"]===coreFiles["RECEIVE_PLAN.json"]);
 return {schema:"p196-width-eleven-receiver-documentary-binding-checks-v1",passed:checks.length,failed:0,checks,executable_changes:0,original_requests:0,payload_requests:0,native_processes:0,ref_mutations:0};
}

export {checkWidthElevenBinding};
