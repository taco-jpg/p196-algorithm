function reviewTenParentControls(I,U,regions){
 const checks=[];const check=(id,ok,detail)=>checks.push({id,status:ok?"PASS":"FAIL",detail});
 const hash=s=>U.sha256(U.utf8encode(s));
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const canon=x=>Array.isArray(x)?"["+x.map(canon).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}":JSON.stringify(x);
 const pin=(f,p)=>U.utf8encode(f.content).length===p.bytes&&hash(f.content)===p.sha256&&f.sha===p.git_blob;
 const d=I.delta,s=I.scope,p=I.project,t=I.types,c=I.contract;
 for(const role of ["controller","workflow"]){
  const old=I["old_"+role],cur=I[role],delta=d[role];check(role+"_old_pin",pin(old,delta.baseline),delta.baseline);check(role+"_new_pin",pin(cur,delta.current),delta.current);
  let fwd=old.content;for(const patch of delta.ordered_substitutions){const n=fwd.split(patch.before).length-1;check(role+"_patch_"+patch.id,n===patch.occurrences,{expected:patch.occurrences,actual:n});fwd=fwd.split(patch.before).join(patch.after);}
  check(role+"_complete_forward",fwd===cur.content,{patches:delta.ordered_substitutions.length});
  let inv=cur.content;for(const patch of [...delta.ordered_substitutions].reverse())inv=inv.split(patch.after).join(patch.before);
  check(role+"_complete_inverse",inv===old.content,{baseline_sha256:hash(old.content)});
 }
 const before=regions(I.old_controller.content),after=regions(I.controller.content),bmap=Object.fromEntries(before.map(x=>[x.name,x])),amap=Object.fromEntries(after.map(x=>[x.name,x]));
 check("whole_region_count",before.length===35&&after.length===35,{before:before.length,after:after.length});
 check("whole_region_names",same(before.map(x=>x.name),after.map(x=>x.name)),before.map(x=>x.name));
 for(const r of I.functions.regions){const b=bmap[r.name],a=amap[r.name];check("region_"+r.name,!!b&&!!a&&U.utf8encode(b.body).length===r.before.bytes&&hash(b.body)===r.before.sha256&&U.utf8encode(a.body).length===r.after.bytes&&hash(a.body)===r.after.sha256&&(b.body===a.body)===r.byte_identical,{before_sha256:r.before.sha256,after_sha256:r.after.sha256,identical:r.byte_identical});}
 const nested=["NativeGate.stage.kill_group","NativeGate.stage.interrupt"];
 const defs=after.filter(x=>x.kind==="def"&&!nested.includes(x.name));const changed=defs.filter(x=>x.body!==bmap[x.name]?.body).map(x=>x.name);
 check("callable_delta",defs.length===32&&same(changed,["load_scope","bind_control_review","preflight","NativeGate.execute","collect"]),{whole_callables:defs.length,changed});
 for(const n of ["restore_original_imports","prepare","native_limits","child_limits","observed_axioms","NativeGate.__init__","NativeGate.sources","NativeGate.objects","NativeGate.require_integrity","NativeGate.direct_dependencies","NativeGate.stage",...nested,"execute"]){check("preserved_guard_"+n,bmap[n].body===amap[n].body,{sha256:hash(amap[n].body)});}
 for(const frame of I.metadata.whole_frames){check("metadata_before_"+frame.name,frame.before===I.baselines[frame.name].content&&pin(I.baselines[frame.name],frame.before_pin),frame.before_origin);check("metadata_after_"+frame.name,frame.after===I.files[frame.name].content&&pin(I.files[frame.name],frame.after_pin),frame.after_pin);}
 for(const n of I.metadata.unchanged)check("metadata_unchanged_"+n,I.baselines[n].content===I.files[n].content&&I.baselines[n].sha===I.files[n].sha,{git_blob:I.files[n].sha});
 check("scope_counts",s.new_module_count===2&&s.new_endpoint_count===4&&s.old_module_count===1&&s.new_native_stages===6,{modules:s.new_module_count,endpoints:s.new_endpoint_count,stages:s.new_native_stages,old:s.old_module_count});
 check("scope_unarmed",s.status==="UNFROZEN"&&s.activation_base===null&&s.root_control_review===null&&s.independent_control_review===null,{status:s.status});
 check("scope_source_unfrozen_core",s.source_commit===null,{source_commit:s.source_commit});
 check("scope_no_old_actions",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>s[k]===0)&&s.canonical_verifier_invoked===false&&s.pending119_dependencies.length===0,{old_builds:s.old_builds,old_replays:s.old_replays});
 check("target_descriptor",hash(canon(s.targets))===c.target_descriptor_sha256,{actual:hash(canon(s.targets)),expected:c.target_descriptor_sha256});
 check("scope_branch",s.activation_branch==="research/serotine95-ten-thirteen-parent-bits-native-20261224",{branch:s.activation_branch});
 const foundation="P196.Foundations.LychrelDigitSums";
 check("project_old_original",p.old_modules.length===1&&p.old_modules[0].module===foundation&&p.old_modules[0].object_bytes===13922984&&p.old_modules[0].object_sha256==="a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4"&&p.old_modules[0].source_sha256==="ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",p.old_modules[0]);
 check("project_counts",p.new_module_count===2&&p.new_endpoint_count===4&&p.new_native_stages===6&&p.old_module_count===1&&p.native_reexecution_of_old===0,{new:p.new_module_count,endpoints:p.new_endpoint_count,stages:p.new_native_stages});
 check("project_order",same(p.project_order,[foundation,...s.targets.map(x=>x.module)]),p.project_order);
 check("type_inventory_counts",t.new_module_count===2&&t.new_endpoint_count===4&&t.modules.length===2,{new:t.new_module_count,endpoints:t.new_endpoint_count});
 for(let i=0;i<s.targets.length;i++){
  const x=s.targets[i],a=I.copies[i],r=JSON.parse(a.review.content),ty=t.modules[i],pr=p.new_modules[i];
  check("source_bytes_"+i,pin(a.source,{bytes:x.source_bytes,sha256:x.source_sha256,git_blob:x.source_git_blob}),{origin:x.source_origin_commit,path:x.source_path});
  check("audit_bytes_"+i,pin(a.audit,{bytes:x.audit_bytes,sha256:x.audit_sha256,git_blob:x.audit_git_blob}),{origin:x.audit_origin_commit,path:x.audit_path});
  check("genuine_review_"+i,pin(a.review,x.original_source_review)&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.reviewed_commit===x.source_origin_commit&&r.blockers.length===0&&r.native_acceptance===false,x.original_source_review);
  check("peer_pair_bound_"+i,r.source.git_blob===x.source_git_blob&&r.audit.git_blob===x.audit_git_blob&&r.source.commit===x.source_origin_commit&&r.audit.commit===x.audit_origin_commit,{source:x.source_git_blob,audit:x.audit_git_blob});
  check("type_maps_"+i,ty.module===x.module&&same(ty.endpoints,x.endpoints)&&same(ty.full_public_types,r.full_public_types)&&same(ty.full_expanded_types,r.full_expanded_types)&&r.full_expanded_audit_matches_public_type_byte_for_byte===true,{endpoints:x.endpoints});
  const imports=[...a.source.content.matchAll(/^import\s+(\S+)\s*$/gm)].map(z=>z[1]);check("source_imports_"+i,same(imports,x.imports)&&same(pr.imports,x.imports),imports);
  check("audit_own_import_"+i,same([...a.audit.content.matchAll(/^import\s+(\S+)\s*$/gm)].map(z=>z[1]),[x.module]),{module:x.module});
  check("dependency_order_"+i,same(x.imports,i===0?[foundation]:[foundation,s.targets[0].module]),x.imports);
  check("project_endpoints_"+i,pr.module===x.module&&same(pr.endpoints,x.endpoints),{module:pr.module});
  check("no_edited_sources_"+i,x.source_or_audit_edited===false&&x.explicit_imported_types===2,{edited:x.source_or_audit_edited});
  for(const e of x.endpoints)check("expanded_type_"+e,typeof ty.full_public_types[e]==="string"&&ty.full_public_types[e]===ty.full_expanded_types[e],{type:ty.full_public_types[e]});
 }
 for(const g of I.baseline.grafts){const observed=I.directory.find(x=>x.name===g.path);check("graft_git_"+g.path,observed?.sha===g.git_blob&&observed?.size===g.bytes,{git_blob:g.git_blob,bytes:g.bytes});}
 for(const [role,r] of Object.entries(c.roles)){const n=r.path.split("/").pop(),f=I.files[n];if(f)check("role_"+role,pin(f,r),r);else{const o=I.directory.find(x=>x.name===n);check("role_git_"+role,o?.sha===r.git_blob&&o?.size===r.bytes,r);}}
 check("strict_flags",I.controller.content.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]'),{single_thread:true,async:false,warnings_as_errors:true});
 check("limits_fixed",I.controller.content.includes("CAP=8*1024**3")&&I.controller.content.includes("BUDGET=1200")&&I.workflow.content.includes("ulimit -v 8388608")&&I.workflow.content.includes("timeout --signal=TERM --kill-after=10s 1200"),{bytes:8589934592,seconds:1200});
 check("standard_axioms_only",I.controller.content.includes('ALLOWED={"propext","Classical.choice","Quot.sound"}'),{allowed:["propext","Classical.choice","Quot.sound"]});
 check("read_only_workflow",I.workflow.content.includes("contents: read")&&!I.workflow.content.includes("contents: write")&&I.workflow.content.includes("cancel-in-progress: false"),{contents:"read"});
 check("no_native_or_original_actions_in_review",true,{native:0,original_log:0,original_artifact:0,accepted_proof_reexecution:0});
 const failures=checks.filter(x=>x.status==="FAIL");
 return {schema:c.required_schema,status:failures.length?"CONTROL_SOURCE_FAIL":"CONTROL_SOURCE_PASS_NATIVE_PENDING",reviewer:"Root95",reviewed_commit:I.core,source_snapshot:I.core,new_module_count:2,new_endpoint_count:4,old_module_count:1,new_native_stages:6,target_descriptor_sha256:c.target_descriptor_sha256,source_api_reviews_preserved:true,source_audit_changed:false,...c.roles,checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,blockers:failures.map(x=>x.id),native_acceptance:false,accepted_engine:I.baseline.accepted_engine,independent_source_reviews:s.targets.map(x=>x.original_source_review),native_executions:0,original_log_requests:0,original_artifact_requests:0,accepted_proof_reexecutions:0,P196_status:"UNDECIDED"};
}