function verifyLowerRetry(i,U,G){
 const out=[];const ck=(name,ok,data)=>{if(!ok)throw Error(name);out.push({name,status:"PASS",data});};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=s=>{const b=U.utf8encode(s);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};};
 const b=i.baseline,n=i.current,s=n.scope,t=s.targets[0],p=n.patch,r=i.repair.review.parsed;
 ck("complete_controller_forward",b.controller.slice(0,p.offset)+p.new+b.controller.slice(p.offset+p.old.length)===n.controller,p);
 ck("complete_controller_inverse",n.controller.slice(0,p.offset)+p.old+n.controller.slice(p.offset+p.new.length)===b.controller,p);
 ck("sole64hex_literal",p.old.length===64&&p.new.length===64&&/^[a-f0-9]+$/.test(p.old+p.new),{offset:p.offset});
 ck("all_functions_classes_unchanged",b.controller.slice(b.controller.search(/^def /m))===n.controller.slice(n.controller.search(/^def /m)),{top_functions:25,native_methods:7});
 ck("exact47632_controller_bytes",pin(n.controller).bytes===47632,pin(n.controller));
 ck("entire_workflow_unchanged",b.workflow===i.workflow,pin(i.workflow));
 ck("three_modules_four_endpoints_nine_stages_seven_originals",s.targets.length===3&&s.new_module_count===3&&s.new_endpoint_count===4&&s.new_native_stages===9&&s.old_module_count===7,{counts:[3,4,9,7]});
 ck("weak_finite4_descriptors_unchanged",eq(s.targets.slice(1),b.scope.targets.slice(1)),{count:2});
 ck("lower_imports_endpoints_unchanged",eq(t.imports,b.scope.targets[0].imports)&&eq(t.endpoints,b.scope.targets[0].endpoints),{module:t.module});
 ck("unfrozen_no_approvals",s.status==="UNFROZEN"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>s[k]===null),{status:s.status});
 ck("all_old_actions_zero",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>s[k]===0)&&s.canonical_verifier_invoked===false,{old_native_calls:0});
 ck("genuine_standard_source_review",r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING",{schema:r.schema,status:r.status});
 ck("review_exact_pair_and_api",r.reviewed_commit===t.source_origin_commit&&r.module===t.module&&eq(r.endpoints,t.endpoints),{reviewed_commit:r.reviewed_commit});
 ck("review_has_no_blocker_or_native_claim",r.checks_failed===0&&eq(r.blockers,[])&&r.native_acceptance===false,{checks_failed:0,native_acceptance:false});
 ck("review_exact_full_audit_flag",r.full_expanded_audit_matches_public_type_byte_for_byte===true,{value:true});
 for(const role of ["source","audit"]){
  const x=i.repair[role],q=r[role];
  ck(role+"_body_identity",eq(pin(x.content),x.pin),x.pin);
  ck(role+"_scope_identity",t[role+"_origin_commit"]===x.commit&&t[role+"_origin_path"]===x.path&&t[role+"_bytes"]===x.pin.bytes&&t[role+"_sha256"]===x.pin.sha256&&t[role+"_git_blob"]===x.pin.git_blob,{commit:x.commit,path:x.path});
  ck(role+"_genuine_review_identity",q.commit===x.commit&&q.path===x.path&&q.bytes===x.pin.bytes&&q.sha256===x.pin.sha256&&q.git_blob_sha1===x.pin.git_blob,{commit:q.commit,path:q.path});
 }
 ck("audit_unchanged_from_failed_preparation",i.repair.audit.pin.sha256===b.scope.targets[0].audit_sha256&&i.repair.audit.pin.git_blob===b.scope.targets[0].audit_git_blob,i.repair.audit.pin);
 const source=i.repair.source.content,audit=i.repair.audit.content;
 const imports=x=>[...x.matchAll(/^import (.+)$/gm)].map(m=>m[1]),prints=x=>[...x.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 ck("source_imports_exact",eq(imports(source),t.imports),imports(source));
 ck("audit_import_exact",eq(imports(audit),[t.module]),imports(audit));
 ck("both_ordered_axiom_commands_exact",eq(prints(source),t.endpoints)&&eq(prints(audit),t.endpoints),t.endpoints);
 const pub={},expanded={};
 for(const m of source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){const start=m.index+m[0].length;pub[t.module+"."+m[1]]=source.slice(start,source.indexOf(":=",start)).trim();}
 const ex=[...audit.matchAll(/^example\b/gm)];ck("two_public_two_expanded",Object.keys(pub).length===2&&ex.length===2,{count:2});
 ex.forEach((m,j)=>{const start=m.index+m[0].length;expanded[t.endpoints[j]]=audit.slice(start,audit.indexOf(":=",start)).trim();});
 ck("exact_full_source_audit_types",eq(pub,expanded),{endpoints:Object.keys(pub)});
 ck("review_public_map_exact",eq(r.full_public_types,pub),{endpoints:Object.keys(pub)});
 ck("review_expanded_map_exact",eq(r.full_expanded_types,expanded),{endpoints:Object.keys(expanded)});
 for(const [e,type]of Object.entries(pub))ck("full_type_unchanged_"+e,i.prior_types[e]===type,{bytes:U.utf8encode(type).length});
 ck("review_copy_byte_exact",eq(pin(i.repair.review.content),i.repair.review.pin),i.repair.review.pin);
 return{schema:"p196-lower3-native-line-retry-static-controls-v1",status:"PASS",checks_passed:out.length,checks_failed:0,checks:out,native_calls:0,accepted_proof_replays:0,original_payload_reads:0,original_validator_invocations:0,mathematical_source_review_repeated:false};
}
