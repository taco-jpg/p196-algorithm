function verifyIndexRetry(input,U,G){
 const {cfg,r,m,c,f,old}=input,checks=[],ck=(id,ok)=>{checks.push({id,status:ok?"PASS":"FAIL"});if(!ok)throw Error(id);};
 const sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x,eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b));
 const canonical=x=>JSON.stringify(sort(x)).replace(/[\u0080-\uffff]/g,ch=>"\\u"+ch.charCodeAt(0).toString(16).padStart(4,"0"));
 const pin=t=>{const b=U.utf8encode(t);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};};
 function apply(text,ps,inv){for(const p of inv?[...ps].reverse():ps){const from=inv?p.after:p.before,to=inv?p.before:p.after,b=U.utf8encode(text),n=U.utf8encode(from).length;ck(p.id+":"+(inv?"inverse":"forward"),U.utf8decode(b.slice(p.offset,p.offset+n))===from);text=U.utf8decode(b.slice(0,p.offset))+to+U.utf8decode(b.slice(p.offset+n));}return text;}
 ck("controller_two_literals",c.patches.length===2);
 ck("whole_controller_forward",apply(r.baseline_controller.content,c.patches,false)===c.controller);
 ck("whole_controller_inverse",apply(c.controller,c.patches,true)===r.baseline_controller.content);
 ck("workflow_byte_identical",c.workflow===r.baseline_workflow.content);
 ck("fixed_2_5_6_7",eq([m.scope.new_module_count,m.scope.new_endpoint_count,m.scope.new_native_stages,m.scope.old_module_count],[2,5,6,7]));
 ck("original_failed_source_scope_preserved",r.baseline_scope.data.targets[0].source_origin_commit==="18687946c149ab34b0dd0db89d0cc66d7f0d52af");
 ck("no_completed_target_rerun",r.repair_review.data.original_failure.accepted_target_count===0&&r.repair_review.data.original_failure.source_objects_created===0&&r.repair_review.data.original_failure.local_certificate==="NOT_ATTEMPTED");
 ck("unfrozen_null_bindings",m.scope.status==="UNFROZEN"&&m.scope.source_commit===null&&m.scope.activation_base===null&&m.scope.root_control_review===null&&m.scope.independent_control_review===null);
 ck("activation_branch_exact",m.scope.activation_branch===cfg.activation_branch&&c.controller.includes('BRANCH="'+cfg.activation_branch+'"'));
 ck("local_target_exact",eq(m.targets[1],r.baseline_scope.data.targets[1]));
 ck("module_endpoint_order_exact",eq(m.modules,r.baseline_scope.data.targets.map(t=>t.module))&&eq(m.endpoints,r.baseline_scope.data.targets.flatMap(t=>t.endpoints)));
 ck("descriptor_exact",pin(canonical(m.targets)).sha256===m.descriptor&&c.controller.includes('TARGET_DESCRIPTOR_SHA="'+m.descriptor+'"'));
 ck("fixed_hash_guard",c.controller.includes('assert target["source_sha256"]=="'+r.repair_source.pin.sha256+'"'));
 ck("31_protected_callables",f.functions.filter(x=>x.unchanged).length===31&&f.functions.filter(x=>!x.unchanged).map(x=>x.name).join()==="preflight");
 for(const item of f.functions)if(item.unchanged)ck("protected:"+item.name,eq(item.before,item.after));
 const t=m.targets[0],d=r.repair_compatible_review.data;
 ck("genuine_standard_review",d.schema==="p196-independent-source-api-review-v1"&&d.status==="SOURCE_API_PASS_NATIVE_PENDING"&&d.native_acceptance===false&&d.checks_failed===0&&d.blockers.length===0);
 ck("reviewed_source_commit",d.reviewed_commit===cfg.source_commit&&d.reviewed_commit===t.source_origin_commit);
 ck("reviewed_module_endpoints",d.module===t.module&&eq(d.endpoints,t.endpoints));
 ck("explicit_full_audit_flag",d.full_expanded_audit_matches_public_type_byte_for_byte===true);
 ck("genuine_report_complete_pin",eq(pin(r.repair_compatible_review.content),r.repair_compatible_review.pin));
 const reduced=JSON.parse(JSON.stringify(d));delete reduced.full_expanded_audit_matches_public_type_byte_for_byte;delete reduced.source.git_blob_sha1;delete reduced.audit.git_blob_sha1;
 ck("three_alias_exact_inverse",JSON.stringify(reduced,null,2)+"\n"===r.repair_review.content);
 ck("metadata_alias_size195",r.repair_compatible_review.pin.bytes-r.repair_review.pin.bytes===195);
 for(const role of ["source","audit"]){const a=r["repair_"+role],p=pin(a.content),e=d[role];ck(role+"_target_pin",t[role+"_bytes"]===p.bytes&&t[role+"_sha256"]===p.sha256&&t[role+"_git_blob"]===p.git_blob);ck(role+"_review_pin",e.commit===a.commit&&e.path===a.path&&e.bytes===p.bytes&&e.sha256===p.sha256&&e.git_blob_sha1===p.git_blob&&e.git_blob===p.git_blob);}
 ck("audit_wholly_unchanged",r.repair_audit.content===old.records.obstruction_audit.content);
 ck("source_length_delta78",r.repair_source.pin.bytes-old.records.obstruction_source.pin.bytes===78);
 for(const [name,type]of Object.entries(m.sourcePublicTypes)){ck("public_unchanged:"+name,old.metadata.typeInventory.types[name]===type);ck("audit_exact:"+name,m.sourceExpandedTypes[name]===type&&d.full_public_types[name]===type&&d.full_expanded_types[name]===type);}
 ck("source_import_unchanged",eq([...r.repair_source.content.matchAll(/^import (.+)$/gm)].map(x=>x[1]),t.imports)&&eq(t.imports,r.baseline_scope.data.targets[0].imports));
 ck("source_short_commands_unchanged",eq([...r.repair_source.content.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.source_axiom_commands)&&eq(t.source_axiom_commands,r.baseline_scope.data.targets[0].source_axiom_commands));
 ck("audit_FQN_commands_unchanged",eq([...r.repair_audit.content.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.endpoints));
 ck("normalized_exact_pairs",eq(t.source_axiom_commands.map(x=>t.module+"."+x),t.normalized_source_axiom_commands)&&eq(t.normalized_source_axiom_commands,t.endpoints));
 ck("project_and_fulltype_metadata_retained",old.metadata.project.project_order.join()===old.sourceAPI.old_modules.map(x=>x.module).concat(m.modules).join()&&Object.keys(old.metadata.typeInventory.types).length===5);
 ck("caps_flags_unchanged",c.controller.includes('CAP=8*1024**3\nBUDGET=1200')&&c.controller.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]'));
 ck("whole_NativeGate_unchanged",f.functions.filter(x=>x.name.startsWith("NativeGate.")).every(x=>x.unchanged));
 ck("depth2_preserved",c.workflow.includes("fetch-depth: 2"));
 const keys=[...new Set([...c.controller.matchAll(/reviewed\["([^"]+)"\]/g)].map(x=>x[1]))];
 for(const key of keys)ck("actual_review_reader_key:"+key,Object.prototype.hasOwnProperty.call(d,key));
 for(const role of ["source","audit"])for(const key of ["commit","path","bytes","sha256","git_blob_sha1"])ck("actual_role_reader_key:"+role+"."+key,Object.prototype.hasOwnProperty.call(d[role],key));
 for(const key of ["commit","path","local_file","bytes","sha256","git_blob"])ck("actual_review_descriptor_key:"+key,Object.prototype.hasOwnProperty.call(t.original_source_review,key));
 const guard=x=>x.module===t.module&&x.source_sha256===t.source_sha256&&eq(x.source_axiom_commands,t.source_axiom_commands)&&eq(x.audit_axiom_commands,t.endpoints)&&eq(x.source_axiom_commands.map(n=>x.module+"."+n),x.normalized_source_axiom_commands)&&eq(x.normalized_source_axiom_commands,x.endpoints);
 const fixtures=[{name:"actual_repaired_source",expected:true,observed:guard(t)}];
 for(const[name,change]of[["obsolete_source_hash",x=>x.source_sha256=old.records.obstruction_source.pin.sha256],["wrong_module",x=>x.module+="X"],["wrong_short",x=>x.source_axiom_commands[0]="unknown"],["missing_command",x=>x.source_axiom_commands.pop()],["wrong_audit",x=>x.audit_axiom_commands[0]+="X"],["wrong_normalized",x=>x.normalized_source_axiom_commands[0]+="X"]]){const x=JSON.parse(JSON.stringify(t));change(x);fixtures.push({name,expected:false,observed:guard(x)});}
 for(const x of fixtures){x.status=x.expected===x.observed?"PASS":"FAIL";ck("normalization_fixture:"+x.name,x.status==="PASS");}
 return{schema:"p196-one-column-index-native-retry-static-checks-v1",status:"PASS",checks_passed:checks.length,checks_failed:0,checks,normalization_fixtures:fixtures,fixture_scope:"JavaScript model of unchanged strict command-normalization predicates with the newly authenticated exact source hash; no Python/Lean execution.",genuine_source_review:r.repair_review.commit,genuine_metadata_successor:r.repair_compatible_review.commit,source_math_reproof:false,original_logs_fetched:0,artifact_requests:0,original_intake_validator_invocations:0,new_native_calls:0,activation:false,root_ref_mutations:0};
}
