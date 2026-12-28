return function inspectCurrentParityBindings(s, donor, prepared, H) {
const F=s.files,p=s.plan,C=s.cfg,rows=[],D=x=>F[x].data||JSON.parse(F[x].raw);
const canon=x=>x===undefined?"<undefined>":JSON.stringify(x),small=x=>{const z=canon(x);return z.length>240?{json_identity:H.pinText(z)}:x===undefined?"<undefined>":x;};
function eq(id,a,b){rows.push({id,pass:canon(a)===canon(b),actual:small(a),expected:small(b)});}
function yes(id,a){eq(id,!!a,true);}
function contains(path,text,id){yes(id,F[path].raw.includes(text));}
function pin(x){return {bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob};}
try{
for(const d of s.derivatives){
 const source=d.donor.Page?prepared[d.donor.path].raw:donor[d.path].raw;
 eq("derivative.donor."+d.path,H.pinText(source),pin(d.donor));let raw=source;
 for(let i=0;i<d.operations.length;i++){
  const op=d.operations[i], offsets=[];let from=0,at;
  while((at=raw.indexOf(op.before,from))!==-1){offsets.push(at);from=at+op.before.length;}
  eq("derivative.offsets."+d.path+"."+i,offsets,op.offsets);
  eq("derivative.multiplicity."+d.path+"."+i,offsets.length,op.occurrences);
  raw=raw.split(op.before).join(op.after);
 }
 eq("derivative.current."+d.path,raw,F[d.path].raw);
 eq("derivative.pin."+d.path,H.pinText(raw),d.result);
 for(let i=d.operations.length-1;i>=0;i--){
  const op=d.operations[i];
  for(let j=op.offsets.length-1;j>=0;j--){
   const at=op.offsets[j]+j*(op.after.length-op.before.length);
   eq("derivative.inverse_span."+d.path+"."+i+"."+j,raw.slice(at,at+op.after.length),op.after);
   raw=raw.slice(0,at)+op.before+raw.slice(at+op.after.length);
  }
 }
 eq("derivative.inverse."+d.path,raw,source);
}
const contracts=D("acceptance_contracts.json"), binding=D("dependency_binding.json"),
 peer=D("compile_source/independent_source_API_review.json"), root=D("reference/current_Root_source_API_review.json"),
 ep=D("compile_source/harness/endpoint_plan.json"), req=D("requirements.json"), idx=D("checkout_payload_index.json"),
 intake=D("original_intake_contract.json"), dc=D("owned_decoder/binding_contract.json"), role=D("owned_decoder/role_projection.json"),
 stdout=D("stdout_export_contract.json"), named=D("metadata/named_dispatch_fields.json");
for(const [k,v] of Object.entries(contracts.source_api.required_fields))eq("guard.current_peer_field."+k,peer[k],v);
for(const [k,v] of Object.entries(contracts.Root_source_api.required_fields))eq("guard.current_Root_field."+k,root[k],v);
eq("guard.source.publication",binding.current_publication,contracts.current_publication);
eq("guard.distinct_peer_Root",F["compile_source/independent_source_API_review.json"].pin.git_blob===F["reference/current_Root_source_API_review.json"].pin.git_blob,false);
eq("guard.current_peer.source",peer.source_sha256,C.source.sha256);
eq("guard.current_Root.source",root.source.sha256,C.source.sha256);
eq("guard.Root.peer",pin(root.peer_review),F["compile_source/independent_source_API_review.json"].pin);
eq("guard.Root.endpoints",root.peer_consumer.required_review_fields.endpoints,p.endpoints);
eq("guard.Root.external.commit",contracts.current_publication.commit,C.source_commit);
eq("guard.Root.historical.pending",root.publication_status,"PAGE_ONLY_GIT_PENDING");
eq("guard.Root.current.publication_pending",p.source_API_git_publication_pending,false);
for(const [field,path] of Object.entries(s.plan_field_files))eq("plan.hash."+field,p[field],F[path].pin.sha256);
for(const row of p.compile_source_files)eq("compile_source."+row.path,pin(row),F["compile_source/"+row.path].pin);
eq("dispatch.count",named.bindings.length,27);
for(const row of named.bindings)if(row.path!=="source_manifest.json")eq("dispatch.pin."+row.field,row.identity,F[row.path].pin);
eq("dispatch.manifest.future_hash",named.bindings.find(r=>r.field==="source_manifest_sha256").identity,null);
eq("endpoint.names",ep.endpoints.map(r=>r.qualified_name),p.endpoints);
eq("endpoint.basenames",ep.endpoints.map(r=>r.name),["project_run","register_run","four_parities_checked","four_aliases_separated"]);
eq("endpoint.policy.allowance",ep.expected_axioms_policy_is_allowance,true);eq("endpoint.predicted",ep.exact_predicted_axiom_lists,null);
eq("endpoint.forbidden",ep.forbidden_axioms,["sorryAx","Lean.ofReduceBool"]);
const checks=[
 ["compile_source/harness/compile_new_module.py",'if len(rows)!=26 or len({row["path"] for row in rows})!=26',"compiler.operative26"],
 ["compile_source/harness/compile_new_module.py",'if len(rows)!=35 or len({row["path"] for row in rows})!=35',"compiler.operative35"],
 ["compile_source/harness/compile_new_module.py",'if sha(rp)!="'+F["accepted_imports.json"].pin.sha256+'"',"compiler.import_hash"],
 ["compile_source/harness/compile_new_module.py",'if sha(extra_path)!="'+F["compile_source/harness/execution_inputs.json"].pin.sha256+'"',"compiler.protection_hash"],
 ["compile_source/harness/compile_new_module.py",'data["accepted_dependency_modules"]!=13 or data["target_closure_modules"]!=14',"compiler.closure"],
 ["compile_source/harness/compile_new_module.py",'default=120',"compiler.default120"],
 ["restore_inputs.py","REQUIREMENTS_SHA = '"+F["requirements.json"].pin.sha256+"'","restorer.requirements_hash"],
 ["restore_inputs.py","CHECKOUT_INDEX_SHA = '"+F["checkout_payload_index.json"].pin.sha256+"'","restorer.index_hash"],
 ["restore_inputs.py","CHECKOUT_INDEX_BYTES = "+F["checkout_payload_index.json"].pin.bytes,"restorer.index_bytes"],
 ["restore_inputs.py","CHECKOUT_TREE = '"+p.checkout_payload_tree+"'","restorer.checkout_tree"],
 ["restore_inputs.py","requirements['status'] == 'BOUND_EXACT_ACCEPTED_CORE_INPUTS'","restorer.strict_status"],
 ["restore_inputs.py","requirements['source_api_review_pending'] is False","restorer.API_bound"],
 ["restore_inputs.py","len(index['entries']) == 20","restorer.checkout_count"],
 ["restore_inputs.py","index['total_payload_bytes'] == 1260531","restorer.checkout_total"],
 ["restore_inputs.py","index['maximum_payload_bytes'] == 800836","restorer.checkout_max"],
 ["install_new_source.py","contract['source_boundary_commit']=='"+C.source_commit+"'","installer.source_commit"],
 ["install_new_source.py","contract['status']=='BOUND_13_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION'","installer.strict_status"],
 ["install_new_source.py","contract['protected_paths']==35","installer.protection_count"],
 ["require_actual_dependencies.py","publication['source_bundle_files'] == 7","guard.parent_count"],
 ["require_actual_dependencies.py","source_review['endpoint_count'] == 4","guard.endpoint_count"],
 ["require_actual_dependencies.py","root_review['schema'] == '"+C.Root_source_API.schema+"'","guard.Root_schema"],
 ["require_actual_dependencies.py","root_review['status'] == '"+C.Root_source_API.status+"'","guard.Root_status"],
 ["require_actual_dependencies.py","'status': 'PASS_EXACT_ACCEPTED_CORE_IMPORT_BINDING'","guard.strict_success"],
 ["run_first_compile.py","PLAN_SHA = '"+F["plan.json"].pin.sha256+"'","coordinator.plan_hash"],
 ["run_first_compile.py","PROTECTED_COUNT = int('35')","coordinator.protections"],
 ["run_first_compile.py","CORE_IMPORT_COUNT = int('13')","coordinator.imports"],
 ["run_first_compile.py","TARGET_CLOSURE_COUNT = int('14')","coordinator.closure"],
 ["run_first_compile.py","PARENT_SOURCE_COUNT = int('7')","coordinator.parent_count"],
 ["run_first_compile.py","['P196.FoldedDFAMonitor.FinitePrefixCertificate.Core']","coordinator.direct_import"],
 ["run_first_compile.py","parent_inventory['commit'] == plan['compile_preparation_commit']","coordinator.parent_commit_key"],
 ["run_first_compile.py","dependency_readback['status'] == 'PASS_EXACT_ACCEPTED_CORE_IMPORT_BINDING'","coordinator.guard_success"],
 ["run_first_compile.py","manifest['schema'] == 'p196-hosted-rolling-pair-residue-memory-0001-source-manifest-v1'","coordinator.manifest_schema"],
 ["official/run_same_object.py","helper.TIMEOUTS = {'official_kernel_replay': 120, 'imported_axiom_audit': 60}","wrapper.explicit_helper_timeouts"],
 ["official/run_same_object.py","fresh_endpoint_audits=4","wrapper.endpoint_invocation"],
 ["official/run_same_object.py","'fresh_endpoint_audits': 4","wrapper.endpoint_receipt"],
 ["official/run_same_object.py","cr['timeout_seconds'] == 120","wrapper.compile_limit"],
 ["official/run_same_object.py","step['timeout_seconds'] == {'official_kernel_replay': 120, 'imported_axiom_audit': 60}[kind]","wrapper.stage_limits"],
 ["official/run_same_object.py","need(len(closure) == 14","wrapper.closure"],
 ["workflow.yml.draft","branches: ["+p.branch+"]","workflow.branch"],
 ["workflow.yml.draft","group: research-41ada-batch31-symbol-eight-parity-0001-first-compile","workflow.concurrency"],
 ["workflow.yml.draft","timeout-minutes: 45","workflow.outer_limit"],
 ["workflow.yml.draft","contents: read\n  actions: read","workflow.permissions"],
 ["workflow.yml.draft","persist-credentials: false","workflow.credentials"],
 ["workflow.yml.draft","            "+C.source_prefix+"\n","workflow.source_checkout"],
 ["workflow.yml.draft","/tmp/p196_batch31_symbol_eight_parity_0001_first_compile_staging","workflow.stage_custody"]
];
for(const [path,text,id] of checks)contains(path,text,id);
eq("coordinator.exact_endpoint_list",F["run_first_compile.py"].raw.includes("plan['endpoints'] == "+JSON.stringify(p.endpoints)),true);
for(const alias of ["download_bootstrap_artifacts.py","restore_runtime_portable.py"])eq("bootstrap.alias."+alias,F[alias].raw,F["helpers/"+alias].raw);
eq("bootstrap.workflow_always",F["workflow.yml.draft"].raw.split("if: always()").length-1,2);
for(const path of ["run_first_compile.py","restore_inputs.py","install_new_source.py","require_actual_dependencies.py","official/run_same_object.py","compile_source/harness/compile_new_module.py","workflow.yml.draft","print_retained_diagnostics.py","owned_decoder/decode_owned_original.js"]){
 eq("operative.pending."+path,/@PENDING_[A-Z0-9_]+@/.test(F[path].raw),false);
 const keys=Array.from(F[path].raw.matchAll(/\bplan\[['"]([^'"]+)['"]\]/g)).map(x=>x[1]);
 eq("operative.plan_keys."+path,Array.from(new Set(keys)).filter(k=>!(k in p)),[]);
}
eq("roles.count",role.roles.length,37);eq("roles.unique",new Set(role.roles.map(r=>r.role)).size,37);
eq("roles.paths_unique",new Set(role.roles.map(r=>r.canonical_expected_path)).size,37);
for(const r of role.roles){
 const js=r.javascript_expression.match(/^([A-Z]+)\+'([^']+)'$/);
 const py=r.python_expression.match(/^([A-Za-z]+) \/ '([^']+)'$/);
 yes("role.js_shape."+r.role,!!js);yes("role.py_shape."+r.role,!!py);
 if(js)eq("role.path."+r.role,role.variables[js[1]]+js[2],r.canonical_expected_path);
 if(py)eq("role.python."+r.role,role.variables[py[1]==="package"?"PACKAGE":py[1]]+"/"+py[2],r.canonical_expected_path);
 contains("print_retained_diagnostics.py","('"+r.role+"', "+r.python_expression+", "+r.python_root+")","role.producer."+r.role);
 contains("owned_decoder/decode_owned_original.js","['"+r.role+"',"+r.javascript_expression+"]","role.decoder."+r.role);
}
eq("roles.stdout",stdout.roles.map(r=>r.role),role.roles.map(r=>r.role));
eq("roles.binding",dc.roles.map(r=>r.role||r),role.roles.map(r=>r.role));
for(const [label,obj] of [["stdout",stdout],["decoder",dc],["intake",intake]]) {
 eq(label+".role_count",obj.role_count,37);eq(label+".file_bound",obj.maximum_file_bytes,4194304);
 eq(label+".total_bound",obj.maximum_total_bytes,16777216);eq(label+".chunk",obj.chunk_bytes,3072);
 eq(label+".whole_bound",obj.maximum_original_utf8_bytes,67108864);
}
eq("intake.owner",intake.owner,"Root");eq("intake.original_budget",intake.original_log_request_budget,1);
eq("intake.decoder_budget",intake.decoder_invocation_budget,1);eq("intake.archive_budget",intake.archive_read_budget,0);
eq("intake.six_steps",intake.sequence.length,6);
yes("intake.four_audit_prose",intake.sequence[5].includes("four-endpoint"));
eq("intake.actual",intake.actual_source_commit,null);eq("intake.raw",intake.raw_log,null);
eq("intake.decoder_calls",intake.decoder_invocations,0);
eq("decoder.future_context",dc.actual_provider_workspace,null);
eq("source.print_count",F["compile_source/"+C.name+".lean.txt"].raw.split("\n").filter(x=>x.startsWith("#print axioms ")).length,4);
} catch(e){rows.push({id:"checker_exception",pass:false,error:e.message});}
return {schema:"p196.parity4595.current_binding_checks.v1",scope:"Exact new derivatives and consumed metadata; no donor validator, Lean predicate, fixture, producer or decoder execution.",checks:rows,successful:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),subject_calls:0,old_validators_replayed:0};
};