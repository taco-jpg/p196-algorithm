function verifyFull34PostAuditHostSource(input,U){
 "use strict";
 const checks=[];
 const need=(ok,label,detail=null)=>{if(!ok)throw Error(label);checks.push({label,status:"PASS",detail});};
 const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
 const eq=(a,b,label)=>need(canon(a)===canon(b),label);
 const rec=x=>({bytes:x.bytes??x.size,sha256:x.sha256,computed_git_blob:x.computed_git_blob??x.git_blob});
 const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const auth=(item,label)=>{const raw=item.body??item.raw;need(typeof raw==="string",label+" full text");eq(id(raw),rec(item.record),label+" whole byte identity");return raw;};
 need(input.schema==="p196-full34-post-audit-complete-source-input-v2","complete bound source-input schema");
 need(input.qualification==="SOURCE_ONLY_ACTUAL362_CUSTODY_BOUND_CURRENT_FULL34_EXECUTION_UNBOUND","custody-only source qualification");
 const paths=input.runtime_files,dir=input.directory;
 need(Object.keys(paths).length===27,"exact27 selected runtime inputs");
 for(const [path,item]of Object.entries(paths)){
  need(!path.startsWith("/")&&!path.includes("..")&&!path.includes("\\"),"safe source path "+path);
  auth(item,"selected "+path);
 }
 const selected=name=>{const p=dir+"/"+name;need(p in paths,"selected file "+name);return paths[p].raw;};
 const host=selected("a0_full34_host.py"),specRaw=selected("host-spec.json"),spec=JSON.parse(specRaw);
 const selector=selected("compact_companion.py"),workflow=selected("workflow.inactive.yml"),activation=JSON.parse(selected("run-activation.json"));
 const inv=JSON.parse(auth(input.inverse,"full positioned inverse"));
 eq(inv.selected_directory,dir,"inverse selected directory");
 eq(inv.counts,{pairs:27,changed:5,created:1,literal:21,stages:67,positions:98},"complete27/67/98 inverse counts");
 need(Object.keys(inv.source_pool).length===38,"all38 before/after/draft source texts");
 for(const [sha,raw]of Object.entries(inv.source_pool))need(id(raw).computed_git_blob===sha,"source-pool identity "+sha);
 let stages=0,positions=0,changed=0,created=0;
 for(const pair of inv.pairs){
  let text=inv.source_pool[pair.before_ref];
  need(typeof text==="string"&&typeof inv.source_pool[pair.after_ref]==="string","complete pair "+pair.after_path);
  eq(id(text),rec(pair.before_record),"pair before "+pair.after_path);
  eq(id(inv.source_pool[pair.after_ref]),rec(pair.after_record),"pair after "+pair.after_path);
  need(paths[pair.after_path]?.raw===inv.source_pool[pair.after_ref],"selected pair bytes "+pair.after_path);
  if(pair.before_path===null)created++;else if(pair.before_ref!==pair.after_ref)changed++;
  for(const s of pair.stages){
   stages++;positions+=s.positions.length;eq(id(text),rec(s.before_identity),"stage before "+stages);
   for(const p of s.positions.slice().sort((a,b)=>b.offset-a.offset)){
    need(Number.isSafeInteger(p.offset)&&p.offset>=0&&text.slice(p.offset,p.offset+p.before.length)===p.before,"positioned original "+stages+"@"+p.offset);
    text=text.slice(0,p.offset)+p.after+text.slice(p.offset+p.before.length);
   }
   eq(id(text),rec(s.after_identity),"stage after "+stages);
  }
  need(text===inv.source_pool[pair.after_ref],"complete forward pair "+pair.after_path);
  for(const s of pair.stages.slice().reverse()){
   let shift=0;const ps=s.positions.slice().sort((a,b)=>a.offset-b.offset).map(p=>{const q={...p,at:p.offset+shift};shift+=p.after.length-p.before.length;return q;});
   for(const p of ps.reverse()){
    need(text.slice(p.at,p.at+p.after.length)===p.after,"reverse fragment "+s.label+"@"+p.at);
    text=text.slice(0,p.at)+p.before+text.slice(p.at+p.after.length);
   }
  }
  need(text===inv.source_pool[pair.before_ref],"complete inverse pair "+pair.before_path);
 }
 eq({changed,created,stages,positions},{changed:5,created:1,stages:67,positions:98},"aggregate actual inverse");
 const baseline=role=>{const p=inv.pairs.find(x=>x.role===role);need(!!p,"baseline role "+role);return inv.source_pool[p.before_ref];};
 const oldHost=baseline("controller"),oldSpec=JSON.parse(baseline("spec"));
 const parse=Function("return ("+input.function_parser+");")();
 const fn=(raw,name,indent=0)=>{const a=parse(raw).filter(x=>x.name===name&&x.indent===indent);need(a.length===1,"unique function "+name);return a[0].body;};
 for(const name of ["verified_module","complete_record","export_original_component_bindings"])eq(fn(host,name),fn(oldHost,name),"literal unchanged "+name);
 for(const name of ["bound_inventory","actual_component_binding"])eq(fn(host,name,4),fn(oldHost,name,4),"literal unchanged method "+name);
 eq(fn(host,"execute_component",4),fn(oldHost,"execute_component",4).replaceAll("a0-full34-post-remaining3","a0-full34-post-audit"),"only source namespace changes in native invocation");
 for(const key of ["component","native_limits","preparation_limits","accepted_next18","compact_parent","accepted_next18_input","retained352","retained352_input","retained352_accepted_prefix","output_raw_contract","host_binding_export"])eq(spec[key],oldSpec[key],"literal selected contract "+key);
 eq(spec.retained356_producer_reference,oldSpec.producer_reference,"historical remaining3 producer preserved");
 eq(spec.retained356_native_contract,oldSpec.parent_native_contract,"historical failure/success contract preserved");
 need(spec.component.controller.computed_git_blob==="ca84f90bdde5de381222acac8453315bcfb59194"&&spec.component.parent_helper.computed_git_blob==="23dae717b3a191fb3300581373dd86eb1bbe8087","literal full34 component and physical349 helper");
 eq(spec.component.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"same finite1200 current native group");
 need(spec.component.native_prior_debits.wall_seconds===0&&spec.component.native_prior_debits.cpu_seconds===0&&spec.native_limits.virtual_memory_bytes===8589934592,"no unrelated native debit or memory change");
 eq([spec.counts.parent_objects,spec.counts.parent_context_files,spec.counts.initial_context_files,spec.counts.final_objects,spec.counts.final_context_files],[27,66,70,29,72],"full34 context sequence unchanged");
 eq([spec.counts.new_source_compiles,spec.counts.new_object_replays,spec.counts.new_full_audits,spec.counts.new_full_endpoints,spec.counts.explicit_arguments,spec.counts.native_stages],[2,2,2,2,34,6],"only two full17 native groups");
 need(spec.counts.audit_objects_installed===0&&spec.counts.remaining3_objects_installed===0&&spec.counts.retained352_objects_installed===0,"other contexts give zero installation credit");

 const prodHost=auth(input.producer.host,"literal audit host"),prodSpec=JSON.parse(auth(input.producer.spec,"literal audit spec"));
 auth(input.producer.workflow,"literal audit workflow");const prodNative=auth(input.producer.native,"literal audit native");
 const prodScope=JSON.parse(auth(input.producer.scope,"literal audit native scope"));
 auth(input.producer.index,"complete producer index");auth(input.producer.contract,"complete producer contract");auth(input.producer.root_source_review,"integrated source review");
 for(const [key,role]of [["host","host"],["spec","spec"],["inactive_workflow","workflow"],["native_controller","native"],["native_scope","scope"],["root_source_review","root_source_review"]])eq(spec.producer_reference[key],rec(input.producer[role].record),"producer pin "+key);
 eq(spec.producer_reference.workflow,prodSpec.workflow,"exact original audit workflow interface");
 eq(spec.producer_reference.native_prior_debits,prodSpec.native_prior_debits,"original audit prior1000/894 preserved as history");
 eq(spec.producer_reference.runtime,prodSpec.runtime,"exact R95 producer contract");
 const records=Object.fromEntries(prodSpec.source_files.map(r=>[r.path,rec(r)]));
 for(const [key,role]of [["controller_path","host"],["spec_path","spec"],["inactive_path","inactive_workflow"]])records[prodSpec.workflow[key]]=spec.producer_reference[role];
 eq(spec.producer_reference.source_records,records,"complete original14 audit source closure");
 need(Object.keys(records).length===14,"literal14 producer source count");
 eq(spec.parent.producer_scope,prodSpec.counts,"producer count dictionary is emitted collector scope");
 eq(spec.parent.output_prefix,prodSpec.paths.output_directory+"/","exact current audit prefix");
 eq(spec.parent.nested_current356_member,prodSpec.paths.archive,"exact retained356 member");
 eq(spec.parent.runtime_cache_member,prodSpec.paths.runtime_zip,"exact R95 cache member");
 eq(spec.parent.primary_binding_member,prodSpec.paths.binding,"exact primary binding member");
 eq(spec.retained356.artifact,prodSpec.parent.artifact,"genuine retained356 whole archive");
 eq(spec.retained356.primary_binding_record,prodSpec.parent.binding_record,"genuine retained356 binding bytes");
 eq([spec.retained356.regular_files,spec.retained356.primary_payload_files],[1756,1755],"genuine356 member counts");
 for(const k of ["source_commit","base_commit","run_id","job_id","attempt"])eq(spec.retained356[k],prodSpec.parent[k],"historical356 execution "+k);
 eq(spec.retained356_context_records,prodSpec.parent.context_records,"complete original89 context byte records");
 eq(spec.retained356_native_original_records,prodSpec.parent.native_original_records,"complete original64 native records");
 eq(spec.producer_reference.revised_context_records,Object.fromEntries(Object.entries(prodScope.revised_context_projection).map(([k,v])=>[k,rec(v)])),"source-derived direct audit89 context");
 const attempt=U.parseLosslessJSON(auth(input.retained356.original_attempt,"genuine356 original attempt")).value;
 eq(spec.retained356.observed_attempt_status,attempt.status,"genuine failed356 status");
 eq(spec.retained356.observed_native_attempt_record,rec(input.retained356.original_attempt.record),"genuine356 attempt pin");
 need(spec.retained356.observed_host_status==="FAILED_NO_FULL_THREE_MODULE_ACCEPTANCE"&&spec.retained356.observed_acceptance_present===false&&spec.retained356.observed_acceptance_record===null,"no retrospective356 batch acceptance");
 for(const [key,role]of [["host","host_source"],["spec","host_spec"],["inactive_workflow","host_workflow"]]){auth(input.retained356[role],"historical356 "+role);eq(spec.retained356_producer_reference[key],rec(input.retained356[role].record),"historical producer pin "+key);}
 const nineteen=["oldest-audit-resume-parent-validation.json","oldest-audit-resume-acceptance.json","attempt-result.json"];
 for(const phase of ["before-native","after-native"]){nineteen.push("compiler-"+phase+".json");for(const leaf of ["started.json","process-result.json","stdout.bin","stderr.bin"])nineteen.push("stages/compiler-"+phase+"/"+leaf);}
 nineteen.push("stage-inputs/01-audit.json","stage-results/01-audit.json");for(const leaf of ["started.json","process-result.json","stdout.bin","stderr.bin"])nineteen.push("stages/01-audit/"+leaf);
 eq(spec.producer_reference.success_native_members,nineteen.sort(),"exact19 producer native originals");
 need(new Set(nineteen).size===19&&spec.producer_reference.host_binding_export.members.length===2,"19+2 records remain distinct");
 for(const token of [spec.parent.expected_primary_schema,spec.parent.expected_source_schema,spec.parent.expected_result_schema,spec.parent_native_contract.success_status,spec.parent_native_contract.failure_status])need(prodHost.includes(token)||prodNative.includes(token),"literal producer schema/status "+token);
 for(const token of [spec.parent_native_contract.attempt_schema,spec.parent_native_contract.acceptance_schema])need(prodNative.includes(token),"literal native outcome schema "+token);
 const handoff=JSON.parse(auth(input.root362_handoff,"Root actual362 custody handoff"));
 auth(input.root362_custody,"complete actual362 Root custody report");
 need(handoff.status==="GENUINE_COMPLETE_HOST_CUSTODY_NO_PARENT_NATIVE_CREDIT_REQUIRED","Root custody-only handoff qualification");
 for(const [k,v]of Object.entries(handoff.parent))eq(spec.parent[k],v,"exact observed362 authority "+k);
 eq(spec.parent.root_custody_review_record,rec(input.root362_custody.record),"exact complete Root custody report bytes");
 need(paths[spec.parent.root_custody_review_file]?.raw===input.root362_custody.body,"Root custody body has its exact publication path");
 need(spec.parent.root_native_admission===null&&spec.parent.independent_native_review===null,"no current audit theorem credit fabricated");
 need(Object.values(spec.future).every(x=>x===null),"current full34 execution still NULL");
 need(spec.skeleton.actual_parent_authority_bound===true&&spec.skeleton.activation_allowed===false,"custody bound but activation unavailable");
 need(activation.state==="INACTIVE_SOURCE_ONLY"&&activation.parent_artifact_id===17971991313&&activation.base_commit===null&&activation.root_host_review===null&&activation.fresh_carrier_clearance===null,"bound past parent with NULL current activation");
 eq(activation.controller_git_blob,id(host).computed_git_blob,"inactive host pin");eq(activation.spec_git_blob,id(specRaw).computed_git_blob,"inactive spec pin");
 eq(activation.selector_git_blob,id(selector).computed_git_blob,"inactive selector pin");eq(activation.workflow_git_blob,id(workflow).computed_git_blob,"inactive workflow pin");
 need(host.includes('SPEC_GIT = "'+id(specRaw).computed_git_blob+'"'),"host exact selected spec");
 need(selector.includes("HOST = "+JSON.stringify(id(host))),"selector exact selected host");
 for(const raw of [host,specRaw,selector])need(workflow.includes(id(raw).computed_git_blob),"workflow byte gate "+id(raw).computed_git_blob);
 need(workflow.includes("      - "+spec.workflow.active_path)&&workflow.includes("      - "+spec.branch),"isolated own-workflow and branch trigger");
 need(workflow.includes("include-hidden-files: true")&&workflow.includes("compression-level: 0")&&workflow.includes("timeout-minutes: 90"),"complete primary and finite job policy");
 need(workflow.includes("steps.primary.outcome == 'success'")&&workflow.includes("continue-on-error: true")&&workflow.includes("timeout-minutes: 5"),"optional selection after complete primary only");

 const sourceFn=fn(host,"source_preflight"),runFn=fn(host,"run",4),outerFn=fn(host,"authenticate_audit_primary",4);
 const retainedFn=fn(host,"authenticate_retained356",4),nestedFn=fn(host,"authenticate_retained352_and349",4),parentFn=fn(host,"materialize_parent27",4),retireFn=fn(host,"retire_derived_next18",4),collectFn=fn(host,"collect");
 need(sourceFn.includes("require_future_parent_ready(spec)")&&sourceFn.includes('changed == {w["active_path"]: "A", w["activation_path"]: "M"}'),"bound custody and exact two-path activation before intake");
 eq((host.match(/self\.acquire\(token\)/g)||[]).length,1,"one inherited current archive acquisition call");
 need(runFn.indexOf("self.current_job(token)")<runFn.indexOf("self.acquire(token)")&&runFn.indexOf("self.acquire(token)")<runFn.indexOf("self.authenticate_audit_primary(path)")&&runFn.indexOf("self.authenticate_audit_primary(path)")<runFn.indexOf("self.execute_component()"),"current metadata/intake/authentication/native order");
 for(const token of ['self.stream_member(archive,members[prefix+name],files[name],destination)','binding["whole_current356_verified"] is True','binding["direct_runtime_cache_verified"] is True','self.bound_inventory(','self.parent_member_records.update(materialized)','with archive.open(members[prefix+nested_name],"r") as member_stream:','require(member_stream.seekable()','with zipfile.ZipFile(member_stream,"r") as retained:','self.authenticate_retained356(retained)'])need(outerFn.includes(token),"outer whole-byte and local-route guard "+token);
 const commit=outerFn.indexOf("self.audit_authenticated = True");
 need(commit>outerFn.indexOf("optional_original(")&&commit>outerFn.indexOf("self.observed_audit ="),"audit authority flag only after all original/status joins");
 need(!outerFn.slice(0,commit).includes("self.audit_authenticated"),"closed Root blocker: no premature False-flag precondition");
 need(parentFn.includes("self.audit_authenticated and self.remaining3_authenticated"),"accepted27 materialization retains final audit-authority guard");
 need(outerFn.indexOf("self.stream_member(")<outerFn.indexOf("self.authenticate_retained356("),"all current payload hashes before virtual356 interpretation");
 need(retainedFn.includes('self.spec["retained356"]')&&retainedFn.includes('self.spec["retained356_producer_reference"]')&&retainedFn.includes('self.spec["retained356_native_contract"]'),"retained356 reads its own exact historical contract");
 need(nestedFn.includes('self.spec["retained356"]')&&nestedFn.includes('with outer.open(outer_members[member], "r") as stream352:')&&nestedFn.includes('self.stream_member('),"whole352 remains authenticated virtual view");
 need(!retainedFn.includes("ZipFile(path")&&!nestedFn.includes("copyfile"),"no added disk copy for virtual356/352");
 need(parentFn.includes('self.spec["retained356"]')&&parentFn.includes('len(records) == inp["files"] == 38'),"exact38 helper files come from retained accepted349 snapshot");
 for(const token of ['context == ref["revised_context_records"]','len(context) == 89','len(required) == len(set(required)) == 21','len(expected_inputs) == 156','"input/"+relative','old_outcome["oldest_full18_audit_admitted"] is False','"mathematical_credit_used_by_full34":0'])need(outerFn.includes(token),"audit input/outcome qualification "+token);
 need(retireFn.includes("self.remaining3_authenticated")&&retireFn.includes("self.component_closed")&&retireFn.includes("whole original primary retained before derived retirement")&&retireFn.includes("before.st_nlink == 1")&&retireFn.includes("target.unlink()"),"single derived349 retirement requires complete nested authority, closed component and whole-byte rechecks");
 need(collectFn.includes('"whole_audit_verified":verified')&&collectFn.includes('"whole356_materializations":0')&&collectFn.includes('"whole352_materializations":0')&&collectFn.includes('"audit_objects_installed_into_full34":0'),"collector reports distinct outer and virtual custody");
 need(collectFn.indexOf("small original counter")<collectFn.indexOf("for directory, dirs, names in os.walk(out"),"request counter is measured before large collection hashes");
 need(selector.includes("matched == set(physical)")&&selector.includes('maximum_upload_roots"] == 9')&&selector.includes('maximum_upload_path_bytes"] == 4096')&&selector.includes("MAX_FILES = 2048")&&selector.includes("MAX_SELECTED_BYTES = 1610612736"),"small exact-prefix upload with complete expansion equality");
 need(selector.includes("OMITTED_NO_PARTIAL_COMPANION_SELECTION")&&selector.includes('"whole349_is_in_this_companion":False'),"companion omission and whole349 exclusion stay honest");
 eq([spec.limits.parent_max_archive_bytes,spec.limits.parent_expanded_bytes],[12884901888,12884901888],"finite12GiB current audit custody");
 eq(spec.limits.nested356_expanded_bytes,10737418240,"finite10GiB virtual356");
 eq([spec.limits.nested352_expanded_bytes,spec.limits.nested349_expanded_bytes],[5368709120,5368709120],"finite5GiB virtual352/derived349");
 eq(spec.limits.collection_total_bytes,17179869184,"finite16GiB current collection");
 for(const token of ["12GiB","10GiB","5GiB","16GiB"])need(spec.limits.source_only_bound_qualification.includes(token),"corrected cap qualification "+token);
 for(const row of spec.source_files){need(row.path in paths,"complete read closure "+row.path);eq(rec(row),paths[row.path].record,"source read pin "+row.path);}
 need(spec.source_files.length===21&&spec.transport.computed_git_blob===oldSpec.transport.computed_git_blob,"exact21 literal source dependencies");
 for(const p of inv.pairs.filter(x=>x.role==="literal_unchanged_dependency"))need(p.before_ref===p.after_ref&&p.stages.length===0,"literal dependency reuse "+p.after_path);
 const correction=inv.pairs.find(x=>x.role==="controller").stages.find(x=>x.label==="Root correction: remove only premature audit_authenticated conjunct");
 need(correction&&correction.positions.length===1&&correction.positions[0].before==="audit_authenticated and self."&&correction.positions[0].after==="","Root guard correction is exactly one conjunct deletion");
 need(inv.root_corrections.numeric_caps_unchanged===true&&inv.root_corrections.parent27_audit_flag_guard_preserved===true,"narrow Root corrections retained explicitly");
 need(inv.source_pool[input.initial_draft_records.host.computed_git_blob]!==undefined&&inv.source_pool[input.initial_draft_records.spec.computed_git_blob]!==undefined,"full initial draft is retained as history");
 eq(input.operations,{old_source_suite_reruns:0,python_execution:0,ast_execution:0,lean_execution:0,native_actions:0,provider_requests:0,original_requests:0,ref_changes:0},"source-only operations and zero repeated suites");
 return {schema:"p196-full34-post-audit-source-checks-v1",status:"PASS_SOURCE_ONLY_ACTUAL362_CUSTODY_BOUND_CURRENT_FULL34_UNBOUND",
 checks_passed:checks.length,checks,selected:{host:id(host),spec:id(specRaw),selector:id(selector),workflow:id(workflow),activation:id(selected("run-activation.json"))},
 inverse:inv.counts,native_scope:{modules:2,endpoints:2,arguments:34,stages:6,parent_objects:27,parent_files:66,initial_files:70,final_objects:29,final_files:72},
 current_audit_parent_custody:spec.parent.artifact,audit_context_role:"CUSTODY_ONLY_NO_MATHEMATICAL_CREDIT",parent_native_admission:null,parent_native_peer:null,current_execution:null,
 provider_requests:0,original_requests:0,native_invocations:0,python_or_ast_invocations:0,old_suite_invocations:0};
}
