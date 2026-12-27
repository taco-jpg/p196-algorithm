function checkNative117CurrentBinding(I,H){
 const checks=[],ck=(name,v)=>checks.push({name,passed:!!v}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const b=JSON.parse(I.before_contract),a=JSON.parse(I.after_contract),rb=JSON.parse(I.before_readiness),ra=JSON.parse(I.after_readiness);
 ck("actual bound sole source parent",eq(I.binding_metadata.parents.map(x=>x.sha),[I.core_metadata.sha]));
 ck("exact twenty additions two documentary modifications",I.binding_delta.filter(x=>x.status==="ADD").length===20&&eq(I.binding_delta.filter(x=>x.status==="MODIFY").map(x=>x.path),["CONTROL_REVIEW_CONTRACT.json","READINESS.json"]));
 ck("bound current source identity",a.reviewed_commit===I.core_metadata.sha&&a.source_identity_binding_pending===false);
 const ai={...a,reviewed_commit:null,source_identity_binding_pending:true};
 ck("whole contract inverse two fields",eq(ai,b));ck("all52 current role pins literal",Object.keys(a.roles).length===52&&eq(a.roles,b.roles));
 ck("bound current readiness",ra.source_core===I.core_metadata.sha&&ra.current_source_identity_bound===true);
 ck("whole readiness inverse two fields",eq({...ra,source_core:null,current_source_identity_bound:false},rb));
 ck("no author control approval",a.current_approval===null&&ra.root_control_review===null&&ra.independent_control_review===null&&ra.activation_base===null);
 ck("all164 whole ordinary current manifest bodies",I.bound_manifest.current_text_files.length===164&&I.manifest_readbacks.length===164&&I.bound_manifest.current_text_files.every((r,i)=>{const x=I.manifest_readbacks[i],e=I.binding_tree.tree.find(e=>e.path===r.path);return x.path===I.prefix+"/"+r.path&&["bytes","sha256","git_blob"].every(k=>x[k]===r[k])&&e?.sha===r.git_blob&&e.size===r.bytes;}));
 ck("actual receipt final sole binding child",eq(I.final_metadata.parents.map(x=>x.sha),[I.binding_metadata.sha]));
 ck("receipt-only exact final delta",I.final_delta.length===1&&I.final_delta[0].status==="ADD"&&I.final_delta[0].path===I.prefix+"/runtime_assembly/PUBLICATION_READBACK.json");
 ck("actual full receipt leaf and byte pins",eq(H(I.receipt.body),I.receipt.pin)&&I.receipt_binding.commit===I.final_metadata.sha&&I.receipt_binding.leaf.sha===I.receipt.pin.git_blob&&I.receipt_binding.leaf.size===I.receipt.pin.bytes);
 ck("whole returned author414 exact separately",I.author_runtime.result.passed===414&&I.author_runtime.result.failed===0);
 ck("whole returned author135 exact separately",I.author_binding.result.passed===135&&I.author_binding.result.failed===0);
 ck("read-only author adapters",I.author_runtime.node_processes===0&&I.author_binding.node_processes===0&&I.author_runtime.native_processes===0&&I.author_binding.original_requests===0);
 return {schema:"p196-native117-independent-current-binding-checks-v1",status:checks.every(x=>x.passed)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.passed).length,checks_failed:checks.filter(x=>!x.passed).length,checks};
}
