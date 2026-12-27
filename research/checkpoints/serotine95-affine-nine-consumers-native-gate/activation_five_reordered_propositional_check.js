function verifyActivation(I,H){
 const C=[],add=(name,pass)=>C.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const r=I.root,p=I.peer,K=I.contract,S=I.scope,M=I.metadata,core="c03a5bf5af0ea5adebbd7e3604bb07bbb1d8a7e9";
 for(const [label,v]of[["root",r],["independent",p]]){
  add(label+" current schema/status",v.schema==="p196-r95-affine-nine-consumers-control-review-v1"&&v.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
  add(label+" current core/source",v.reviewed_commit===core&&v.source_snapshot===core);
  add(label+" counts 5/full5/15/old6",v.new_module_count===5&&v.new_endpoint_count===5&&v.new_native_stages===15&&v.old_module_count===6);
  add(label+" current descriptor",v.target_descriptor_sha256===K.target_descriptor_sha256);
  add(label+" source reviews and no blockers",v.source_api_reviews_preserved===true&&v.source_audit_changed===false&&v.blockers.length===0&&v.checks_failed===0);
  for(const [role,pin]of Object.entries(K.roles))add(label+" literal runtime role "+role,v[role].path===pin.path&&v[role].bytes===pin.bytes&&v[role].sha256===pin.sha256&&v[role].git_blob===pin.git_blob);
 }
 function path(from,to,seen=new Set()){if(from===to)return[from];if(seen.has(from))return null;seen.add(from);for(const q of M[from]?.parents||[]){const k=path(q.sha,to,seen);if(k)return[from,...k];}return null;}
 const paths={};
 for(const [role,sha]of Object.entries(I.requiredAncestors)){const q=path(I.base,sha);paths[role]=q;add("actual activation ancestry "+role,Array.isArray(q));}
 add("actual base gate equals reviewed documentary final",I.baseGate===I.finalGate);
 add("no active prior native workflow",I.activeWorkflow===null);
 add("branch remains previous retirement",I.branchHead==="c0968c4bfdf9c742eb94dcd6b334eae83e0b1275");
 add("concrete unfrozen bound scope",S.status==="UNFROZEN"&&S.source_commit===core&&S.activation_base===null&&S.root_control_review===null&&S.independent_control_review===null);
 add("fixedfive source/audit rows",S.targets.length===5&&S.new_module_count===5&&S.new_endpoint_count===5&&S.new_native_stages===15&&S.old_module_count===6);
 add("same exact workflow bytes",H(I.workflow).sha256==="570d38e1d5d702629f656598cf6ad125034ab55a3c1e1410b5fe4f88c42c6581");
 return{schema:"p196-root95-five-reordered-propositional-activation-checks-v1",checks:C,checks_passed:C.filter(x=>x.pass).length,checks_failed:C.filter(x=>!x.pass).length,blockers:C.filter(x=>!x.pass).map(x=>x.name),actual_ancestor_paths:paths};
}