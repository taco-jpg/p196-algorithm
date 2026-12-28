(function VerifySeventhPrepare02(e,H,G,P,generate,extract){
 const checks=[],same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),ck=(check,ok,detail)=>checks.push({check,result:ok?"PASS":"FAIL",detail}),pin=x=>G.textPin(typeof x==="string"?x:JSON.stringify(x,null,2)+"\n");
 const b=e.baseline,a=e.current,c=e.config;
 ck("exact_successful_baseline",c.baseline.commit==="c81a5e5edeaab6b99625733eb7506061a9c4ce29"&&c.baseline.run===52248310505&&c.baseline.job===161573432175&&c.baseline.conclusion==="success",c.baseline);
 const regenerated=generate(b,c,H,G,P);
 for(const name of ["driver","workflow","outer","static","proof_plan","descriptor"]){ck("complete_reproduction:"+name,same(regenerated[name],a[name]),pin(a[name]));ck("computed_identity:"+name,same(pin(a[name]),a.pins[name]),a.pins[name]);}
 function textApply(t,groups,reverse){for(const g of reverse?[...groups].reverse():groups){const from=reverse?g.after:g.before,to=reverse?g.before:g.after,at=reverse?g.after_offsets:g.before_offsets;for(const offset of [...at].reverse()){if(t.slice(offset,offset+from.length)!==from)throw Error("selected inverse "+g.label);t=t.slice(0,offset)+to+t.slice(offset+from.length);}}return t;}
 for(const [name,gs]of [["driver",a.driver_groups],["workflow",a.workflow_groups]]){ck("full_forward:"+name,textApply(b[name],gs,false)===a[name],gs.length);ck("full_inverse:"+name,textApply(a[name],gs,true)===b[name],gs.length);for(const g of gs)ck("complete_selected_offsets:"+name+":"+g.label,g.count===g.before_offsets.length&&g.count===g.after_offsets.length&&g.count>0,{count:g.count,before:pin(g.before),after:pin(g.after)});}
 function jsonApply(obj,groups,reverse){obj=JSON.parse(JSON.stringify(obj));for(const g of reverse?[...groups].reverse():groups){let x=obj;for(const k of g.path.slice(0,-1))x=x[k];const key=g.path.at(-1),fp=reverse?g.after_present:g.before_present,tp=reverse?g.before_present:g.after_present,f=reverse?g.after:g.before,t=reverse?g.before:g.after;if(Object.prototype.hasOwnProperty.call(x,key)!==fp||(fp&&!same(x[key],f)))throw Error("JSON inverse "+g.path.join("."));if(tp)x[key]=JSON.parse(JSON.stringify(t));else delete x[key];}return obj;}
 for(const name of ["descriptor","proof_plan","static","outer"]){const x=a.json_inverses[name];ck("JSON_forward:"+name,same(jsonApply(b[name],x.groups,false),a[name]),x.groups.length);ck("JSON_inverse:"+name,same(jsonApply(a[name],x.groups,true),b[name]),x.groups.length);for(const g of x.groups)ck("JSON_declared_change:"+name+":"+g.path.join("."),g.before_present!==g.after_present||!same(g.before,g.after),g.path);}
 const oldDecl=extract(b.driver,G),newDecl=extract(a.driver,G),oldTop=oldDecl.filter(x=>x.indent===0),newTop=newDecl.filter(x=>x.indent===0),newNested=newDecl.filter(x=>x.indent>0);
 ck("42_top_level_declarations",oldTop.length===42&&newTop.length===42,42);
 const changed=[];for(let i=0;i<oldTop.length;i++){const x=oldTop[i],y=newTop[i];ck("signature:"+x.name,x.name===y.name&&x.header===y.header,{before:x.header_pin,after:y.header_pin});ck("exact_header_interval:"+y.name,a.driver.slice(y.header_start_utf16,y.header_end_utf16)===y.header&&same(pin(y.header),y.header_pin),y.header);if(x.text!==y.text)changed.push(x.name);else ck("unchanged_complete_body:"+x.name,same(x.pin,y.pin),x.pin);}
 ck("only_five_changed_complete_functions",same(changed,["common","validate_static","build_actual_specification","validate_primitive_plan","prepare"]),changed);
 ck("seven_nested_declarations",newNested.length===7,7);
 for(const y of newNested){const x=oldDecl.find(v=>v.indent===y.indent&&v.name===y.name);ck("unchanged_nested:"+y.name,!!x&&x.header===y.header&&x.text===y.text,y.pin);}
 for(const n of ["REPO","SCHEMA","BASE","BASE_TREE","SOURCE","SOURCE_TREE","SOURCE_PLAN_PATH","SOURCE_PLAN_SHA","SOURCE_PLAN_BYTES","BUNDLE_SHA","BUNDLE_BYTES","B00","UTILITY","LEGACY","PARTITION_TRANSPORT","BASE_HELPER","INTAKE_PLAN_SHA","INTAKE_STATUS","P6","LIMITS","PARENT","ARTIFACTS","SOURCE_BINDING","ORIGINAL_INTAKE","ACCEPTED","NEW_GATE","RESULT_INTAKE","CI","NEW_GATE_PATH","RESULT_INTAKE_PATH","TOOLS_TREE","CATALOG_SHA","VERIFY_SHA","TARGET_ORDER","EXPECTED_COUNTS","EXPECTED_SCOPE","INPUT_VALIDATOR_PATH","INPUT_VALIDATOR_SHA","INPUT_PROFILE","INPUT_PLAN_VALUE","EXPECTED_BASE620","EXPECTED_SCALAR618","ORIGINAL_RUNTIME","ORIGINAL_NATIVE_LIMITS","NATIVE_RESULT_INTAKE"]){
  const x=P.extract(b.driver,n),y=P.extract(a.driver,n);ck("unchanged_fixed_constant:"+n,x.raw===y.raw,pin(x.raw));
 }
 const source=e.source,api=e.source_api,pack=e.source_packet,deps=e.source_dependencies;
 ck("current_source_exact",same(pin(source),c.source),c.source);
 ck("current_source_packet_exact",same(pin(pack),c.source_packet),c.source_packet);
 ck("current_API_exact",same(pin(api),c.source_api),c.source_api);
 ck("current_dependencies_exact",same(pin(deps),c.source_dependencies),c.source_dependencies);
 ck("17_source_headers_two_public_types",api.own_declarations.length===17&&api.public_endpoints.length===2&&same(api.public_endpoints,c.public_endpoints),17);
 ck("source_scope_is_uncompiled",pack.actions.compiler===0&&pack.actions.runtime===0&&pack.actions.proof_replay===0&&pack.current_independent_review===null,pack.status);
 for(const d of api.own_declarations)ck("exact_current_source_declaration:"+d.name,source.includes(d.text)&&source.slice(d.start_utf16,d.end_utf16)===d.text,d.pin);
 ck("one_target_two_endpoints",a.descriptor.targets.length===1&&a.descriptor.scope.endpoint_count===2&&a.proof_plan.target_order.length===1&&a.proof_plan.target_counts.printed_endpoints===2,a.proof_plan.target_order);
 ck("unchanged_native_input",same(a.outer.accepted_input,b.outer.accepted_input)&&same(a.proof_plan.native_input,b.proof_plan.native_input)&&a.outer.accepted_input.pairs===625,a.outer.accepted_input);
 ck("105_complete_accepted_records",e.required105.count===105&&Object.keys(e.required105.records).length===105&&Object.keys(e.actual_map).length===625,105);
 for(const[name,r]of Object.entries(e.required105.records))ck("accepted_record:"+name,same(e.actual_map[name],r),{source:r.source_sha256,object:r.object_sha256});
 ck("sole_target_absent_from_input",!Object.prototype.hasOwnProperty.call(e.actual_map,c.module),c.module);
 ck("accepted105_names_unchanged",same(a.outer.staging.required_project_dependency_names,b.outer.staging.required_project_dependency_names),105);
 ck("accepted_helpers_unchanged",same(a.outer.original_intake,b.outer.original_intake)&&same(a.proof_plan.required_result_intake,b.proof_plan.required_result_intake),a.proof_plan.required_result_intake);
 ck("eighteen_bundle_files",a.static.bundle_files.length===18&&a.static.bundle_file_count===18&&a.static.bundle_bytes===a.static.bundle_files.reduce((n,x)=>n+x.bytes,0),a.static.bundle_bytes);
 for(const row of a.static.bundle_files){const body=e.bundle_bodies[row.path.slice(7)];ck("complete_bundle:"+row.path,typeof body==="string"&&pin(body).sha256===row.sha256&&pin(body).bytes===row.bytes,{sha256:row.sha256,bytes:row.bytes});}
 ck("four_maintenance_files_unchanged",same(a.static.maintenance_files,b.static.maintenance_files)&&a.static.maintenance_files.length===4,4);
 ck("only_two_added_review_data_writes",a.outer.staging.fresh_write_count===30&&a.outer.staging.original_bundle_members===18&&a.outer.staging.evidence_copies.length===b.outer.staging.evidence_copies.length+2,{data:21,total:30,bundle:18});
 ck("preparation_limits_unchanged",same(a.outer.limits,b.outer.limits)&&same(a.proof_plan.limits,b.proof_plan.limits),a.outer.limits);
 ck("source_actuals_null",a.descriptor.actual_source_freeze===null&&a.descriptor.native_result===null&&c.actual_source_freeze===null&&c.native_result===null,null);
 ck("current_source_genuine_bytes",same(pin(e.peer),c.review)&&same(pin(e.peer_checks),c.review_checks)&&same(pin(e.peer_custody),c.review_custody),c.review);
 for(const item of c.review_assertions){let v=item.document==="checks"?e.peer_checks:item.document==="custody"?e.peer_custody:e.peer;for(const k of item.path)v=v[k];ck("source_peer_contract:"+item.document+":"+item.path.join("."),same(v,item.expected),item.expected);}
 const selectors=[...a.workflow.matchAll(/^            \/([^\n]+)$/gm)].map(m=>m[1]);
 ck("137_exact_runtime_selectors",selectors.length===137&&new Set(selectors).size===137,137);
 const expected=e.checkout_paths.map(x=>x.path);ck("all_runtime_paths_selected",same([...selectors].sort(),[...expected].sort()),137);
 for(const [role,p]of [["driver",a.pins.driver],["outer_plan",a.pins.outer],["workflow",a.pins.workflow],["static_inputs",a.pins.static]]){const row=e.checkout_paths.find(x=>x.key===role);ck("current_runtime_control_pin:"+role,!!row&&same({git_blob:row.git_blob,sha256:row.sha256,bytes:row.bytes},p),p);}
 for(const row of e.checkout_paths.filter(x=>x.source==="inherited")){const old=e.baseline_checkout.find(x=>x.path===row.path);ck("preserved_inherited_runtime_leaf:"+row.path,!!old&&old.git_blob===row.git_blob&&old.bytes===row.bytes,{git_blob:row.git_blob,bytes:row.bytes});}
 ck("no_source_target_dispatched_by_preparer",a.static.helper_invocations===0&&a.static.proof_invocations===0&&a.proof_plan.scope.accepted_sources_recompiled===false&&a.proof_plan.scope.accepted_sources_replayed===false,a.proof_plan.scope);
 ck("guarded_review_change_exact",a.driver.includes(c.review_guard_after)&&!a.driver.includes(c.review_guard_before),pin(c.review_guard_after));
 for(const [role,doc,count,expectedPin]of [["source",e.peer_checks,602,c.review_checks],["whole",e.peer_whole,390,c.review_whole_checks],["detached",e.peer_detached,86,c.review_detached_checks]]){ck("root_complete_check_document:"+role,same(pin(doc),expectedPin)&&doc.check_count===count&&doc.checks.length===count&&doc.failures.length===0,expectedPin);for(let i=0;i<doc.checks.length;i++)ck("root_check:"+role+":"+i,doc.checks[i].pass===true,doc.checks[i].name);}
 ck("root_counts_sum",e.peer.check_count===e.peer_checks.check_count+e.peer_whole.check_count+e.peer_detached.check_count,1078);
 ck("root_source_subject_exact",e.peer_whole.candidate===e.peer.subject.commit&&e.peer_whole.tree===e.peer.subject.tree&&e.peer_detached.parent===e.peer.subject.commit,e.peer.subject);
 ck("root_full_custody_report",same(e.peer_custody.report,c.review)&&same(e.peer_custody.manifest,c.review_manifest)&&e.peer_custody.independent_checks===1078,c.review_custody);
 ck("labelled_author_custody_projection_exact",same(e.author_custody.packet,{label:"SEVENTH_PACKET",...e.peer.source_packet})&&same(e.author_custody.api,{label:"SEVENTH_SOURCE_API",...e.peer.source_api})&&same(e.author_custody.dependencies,e.peer.dependencies),c.source_author_custody);
 const failed=checks.filter(x=>x.result==="FAIL");return{schema:"p196.e8-seventh-source-prepare02.author-static-checks.v1",status:failed.length?"FAIL":"PASS_SOURCE_PREPARATION_CONTROLS_ONLY",check_count:checks.length,passed:checks.length-failed.length,failed:failed.length,checks};
})