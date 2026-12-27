function(){
 const {d,p,e,check,hash,body,read,eq}=eval("("+load("JCustody3:ContextSource")+")")();
 const nativeRecords=[];
 load("JCustody3:SavedNativeLog").split("\n").forEach((line,index)=>{
  const m=line.match(/^\d{4}-\d\d-\d\dT[\d:.]+Z (\{.*\})$/);
  if(m){try{const x=JSON.parse(m[1]);if(x&&typeof x==="object")nativeRecords.push({line:index+1,fields:x});}catch{}}
 });
 const actions=nativeRecords.filter(x=>x.fields.name&&Array.isArray(x.fields.command));
 store("JCustody3:NativeActionRecords",actions);store("JCustody3:NativeJsonRecords",nativeRecords);
 check("native.saved_stdout.action_records",actions.length===14,{count:actions.length,names:actions.map(x=>({name:x.fields.name,line:x.line,status:x.fields.status}))});
 const runtime=read("runtime.json");
 check("runtime.compiler_checker_pins",runtime.status==="passed"&&runtime.compiler_sha256===p.runtime.compiler_sha256&&runtime.checker_sha256===p.runtime.checker_sha256,{compiler_sha256:runtime.compiler_sha256,checker_sha256:runtime.checker_sha256,policy:p.runtime});
 check("global.completed_target_prefix",eq(e.completed_targets,p.target_order.slice(0,3))&&eq(d.completed_modules,e.completed_targets),{completed:e.completed_targets});
 check("global.target_bindings_exact",eq(d.original_global_bindings,e.targets),{modules:Object.keys(e.targets)});
 const fields={...e};delete fields.targets;
 check("global.non_target_fields_preserved",eq(d.original_global_fields,fields),{status:e.status,run_id:e.run_id,run_id_type:typeof e.run_id});
 for(let i=0;i<3;i++){
  const mod=d.completed_modules[i],short=mod.split(".").pop(),node="targets/"+String(i).padStart(2,"0")+"_"+short;
  const t=p.targets[mod],local=read(node+"/execution.json"),leaf=read(node+"/target-0.json"),binding=e.targets[mod],src=body("payload/"+t.source),audit=body("audits/"+short+".lean"),ia=body(node+"/AuditTarget0.lean");
  const payload="/home/runner/work/_temp/b-odd-gap-eleven-stage-isolated/payload",ns=mod.replace(/^P196\./,"");
  const prints=(s,owner)=>[...s.matchAll(/^#print axioms\s+([^\s]+)/gm)].map(m=>m[1].includes(".")?m[1]:owner+"."+m[1]);
  check(mod+".whole_local_contract",local.status==="ISOLATED_ACCEPTANCE"&&eq(local.completed_targets,[mod])&&eq(Object.keys(local.targets),[mod])&&eq(local.targets[mod],leaf)&&eq(d.original_local_contracts[mod],local),{member:node+"/execution.json",sha256:hash(body(node+"/execution.json"))});
  check(mod+".one_target_schema",leaf.status==="passed"&&leaf.stage==="complete"&&leaf.module===mod&&eq(leaf.completed_predecessors,[])&&eq(leaf.predecessor_objects,{})&&eq(local.actions,[leaf.build,leaf.replay,leaf.endpoint_audit]),{global_index:i,local_target_index:0,completed_predecessors:leaf.completed_predecessors,predecessor_objects:leaf.predecessor_objects});
  check(mod+".source_bindings",hash(src)===t.source_sha256&&leaf.source_sha256===t.source_sha256&&binding.source_sha256===t.source_sha256&&leaf.source===payload+"/"+t.source&&eq(d.source_targets[mod],t),{member:"payload/"+t.source,sha256:hash(src)});
  const obj=d.binary_pins["payload/"+t.object];
  check(mod+".object_bindings",leaf.object===payload+"/"+t.object&&leaf.object_sha256===obj.sha256&&binding.object_sha256===leaf.object_sha256&&d.object_pins[mod].sha256===leaf.object_sha256,{member:"payload/"+t.object,bytes:obj.bytes,sha256:obj.sha256});
  check(mod+".same_source_object_unchanged",leaf.object_unchanged===true&&leaf.object_unchanged_after_replay===true&&leaf.strict_object_and_replayed_object_identical===true&&leaf.source_unchanged===true,{object_unchanged:leaf.object_unchanged,object_unchanged_after_replay:leaf.object_unchanged_after_replay,strict_object_and_replayed_object_identical:leaf.strict_object_and_replayed_object_identical,source_unchanged:leaf.source_unchanged});
  check(mod+".full_audit_bindings",hash(audit)===t.audit_sha256&&binding.full_type_audit_sha256===t.audit_sha256,{member:"audits/"+short+".lean",sha256:hash(audit)});
  check(mod+".import_audit_source",ia==="import "+mod+"\n"+t.endpoints.map(n=>"#print axioms "+n+"\n").join("")&&hash(ia)===leaf.audit_source_sha256,{member:node+"/AuditTarget0.lean",sha256:hash(ia)});
  check(mod+".endpoint_credit",t.endpoints.length===2&&eq(t.endpoints,t.new_endpoints)&&eq(t.retained_endpoints,[])&&eq(t.definition_endpoints,[])&&eq(leaf.endpoints,t.endpoints)&&eq(binding.endpoints,t.endpoints)&&eq(binding.new_endpoints,t.endpoints)&&binding.new_mathematical_credit===true&&binding.definition_support_credit===false&&binding.verification_role==="new_mathematical_target",{endpoints:t.endpoints,definition_endpoints:binding.definition_endpoints});
  const imports=[...src.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]);
  check(mod+".literal_imports_and_axiom_requests",eq(prints(src,ns),t.endpoints)&&eq(prints(audit,ns),t.endpoints)&&eq(imports,t.imports),{source_prints:prints(src,ns),audit_prints:prints(audit,ns),imports,short_name_owner:ns});
  const n=(audit.match(/^#check\s*\(/gm)||[]).length+(audit.match(/^example(?:\s|:)/gm)||[]).length;
  check(mod+".two_complete_audit_assertions",n===2&&t.endpoints.every(x=>audit.includes(x.split(".").pop())),{count:n,audit_sha256:hash(audit)});
  check(mod+".source_audit_no_escape",!/\b(sorry|admit|unsafe)\b/.test(src.replace(/\/-[\s\S]*?-\//g,""))&&!/\b(sorry|admit|unsafe)\b/.test(audit)&&src.includes("set_option autoImplicit false")&&src.includes("set_option Elab.async false"),{scope:"Complete selected source and full audit; their historical uncompiled comments are unchanged."});
  check(mod+".global_receipt_and_locations",hash(body(node+"/execution.json"))===binding.receipt_sha256&&binding.receipt===node+"/execution.json"&&eq(d.contract_locations[mod],{carrier_members:[],receipt_member:node+"/execution.json",source_member:"payload/"+t.source,audit_member:"audits/"+short+".lean",object_member:"payload/"+t.object}),{receipt:binding.receipt,receipt_sha256:binding.receipt_sha256});
 }
 return{checks:load("JCustody3:Checks").length,failures:load("JCustody3:Checks").filter(x=>!x.pass)};
}
