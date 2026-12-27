function bindFive104Source(I,H) {
 const J=x=>JSON.stringify(x,null,2)+"\n",same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass}),files={},delta=[];
 ok("actual40 source commit",/^[0-9a-f]{40}$/.test(I.core_metadata.sha));
 ok("actual sole installer parent",I.core_metadata.parents.length===1&&I.core_metadata.parents[0].sha===I.expected_parent);
 const read=new Map(I.core_files.map(x=>[x.path,x]));
 ok("176 whole current text bindings",I.core_files.length===176&&read.size===176);
 const changes={"CONTROL_REVIEW_CONTRACT.json":{reviewed_commit:I.core_metadata.sha,source_identity_binding_pending:false},
   "READINESS.json":{source_commit:I.core_metadata.sha,source_identity_binding_pending:false},
   "RUNTIME_SOURCE_BINDING.json":{reviewed_commit:I.core_metadata.sha,source_identity_binding_pending:false}};
 for(const [path,patch]of Object.entries(changes)){
  const before=I.original_documents[path],old=JSON.parse(before),after={...old,...patch},body=J(after);
  ok(path+" actual original pin",["bytes","sha256","git_blob"].every(k=>H(before)[k]===read.get(path)[k]));
  for(const [key,value]of Object.entries(patch))ok(path+" original pending "+key,key==="source_identity_binding_pending"?old[key]===true:old[key]===null);
  const undo={...after};for(const key of Object.keys(patch))undo[key]=old[key];
  ok(path+" exact document inverse",J(undo)===before);
  files[path]=body;delta.push({path,before,after:body,before_pin:H(before),after_pin:H(body),changed_fields:Object.keys(patch)});
 }
 const original=JSON.parse(I.original_documents["CONTROL_REVIEW_CONTRACT.json"]),current=JSON.parse(files["CONTROL_REVIEW_CONTRACT.json"]);
 ok("34 exact roles unchanged",Object.keys(current.roles).length===34&&same(current.roles,original.roles));
 for(const [role,pin]of Object.entries(current.roles)){
  const path=pin.path.slice(I.core_prefix.length+1),actual=read.get(path);
  ok("actual current role "+role,pin.path===I.core_prefix+"/"+path&&actual&&["bytes","sha256","git_blob"].every(k=>actual[k]===pin[k]));
 }
 ok("runtime controller pin unchanged",same(I.runtime_controller_pin,{bytes:current.roles.controller.bytes,sha256:current.roles.controller.sha256,git_blob:current.roles.controller.git_blob}));
 ok("three documentary files only",Object.keys(files).length===3&&!Object.keys(files).includes("scope.json"));
 ok("activation remains unbound",JSON.parse(files["READINESS.json"]).activation_base===null&&JSON.parse(files["RUNTIME_SOURCE_BINDING.json"]).activation_base===null);
 ok("current approval remains false",current.current_approval===false&&JSON.parse(files["READINESS.json"]).current_control_approval===false);
 ok("no source scope cache or execution mutation",I.qualifications.runtime_source_changed===false&&I.qualifications.scope_changed===false&&I.qualifications.cache_changed===false&&I.qualifications.original_requests===0&&I.qualifications.python_or_native_invocations===0);
 return {files,delta,checks:{schema:"p196-five104-source-identity-binding-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,qualification:"Documentary binding to the actual source core only; no current control approval or runtime execution."}};
}
