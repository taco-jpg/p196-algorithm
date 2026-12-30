
const H=new Function(load("dPair_H"))(),g=n=>load("cap_native280_"+n),b=n=>load("cap_native280_baseline_"+n);
const rows=[];const check=(name,ok,evidence)=>{rows.push({name,pass:!!ok,...(evidence===undefined?{}:{evidence})});};
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const delta=g("delta").doc,paths=load("cap_native280_paths"),target=load("cap_native280_target");
for(const n of["runner","workflow","manifest","template","installation","delta","source","audit","source_peer"]){
 check(n+"_whole_fingerprint",same(H.fingerprint(g(n).raw),g(n).pin));
}
for(const doc of delta.executable){
 let raw=b(doc.name).raw;
 for(const [i,x]of doc.groups.entries()){
  const count=raw.split(x.before).length-1;
  check(doc.name+"_forward_group_"+i,count===x.occurrences);
  raw=raw.split(x.before).join(x.after);
 }
 check(doc.name+"_whole_forward",raw===g(doc.name).raw);
 for(const [i,x]of [...doc.groups].reverse().entries()){
  const count=raw.split(x.after).length-1;
  check(doc.name+"_inverse_group_"+i,count===x.occurrences);
  raw=raw.split(x.after).join(x.before);
 }
 check(doc.name+"_whole_inverse",raw===b(doc.name).raw);
}
for(const d of delta.metadata){
 const apply=(input,rev)=>{let x=JSON.parse(JSON.stringify(input));for(const op of d.top_level_operations){
 const present=rev?op.before_present:op.after_present,value=rev?op.before:op.after;if(present)x[op.key]=value;else delete x[op.key];}
 const order=rev?d.original_key_order:d.current_key_order;return Object.fromEntries(order.map(k=>[k,x[k]]));};
 check(d.name+"_metadata_forward",JSON.stringify(apply(b(d.name).doc,false),null,2)+"\n"===g(d.name).raw);
 check(d.name+"_metadata_inverse",JSON.stringify(apply(g(d.name).doc,true),null,2)+"\n"===b(d.name).raw);
}
const helpers=load("cap_native280_builder_helpers");
const parse=new Function("return ("+helpers.pyToJson+")")();
const currentTargetLine=g("runner").raw.split("\n").find(x=>x.startsWith("TARGETS = "));
check("python_target_semantics",same(parse(currentTargetLine.slice(10)),[target]));
let bare=currentTargetLine.replace(/"(?:\\.|[^"\\])*"/g,'""');
check("python_target_no_json_boolean_or_null",!/\b(?:true|false|null)\b/.test(bare));
check("python_target_whole_read_uses_True",bare.includes(":True"));
const manifest=g("manifest").doc,baseline=b("manifest").doc,template=g("template").doc,install=g("installation").doc;
check("manifest_schema",manifest.schema==="p196-closed-accepted-object-carriers-v1");
check("manifest_complete_disabled",manifest.complete===true&&manifest.activation_enabled===false&&same(manifest.unresolved,[]));
check("provider_rows_exact",same(manifest.objects,baseline.objects));
check("provider_import_graph_exact",same(manifest.accepted_imports,baseline.accepted_imports));
const selected=JSON.parse(g("runner").raw.split("\n").find(x=>x.startsWith("SELECTED_PROVIDERS = ")).slice(21));
const modules=manifest.objects.map(x=>x.module);
check("provider_order_exact",same(selected,modules)&&same(selected,JSON.parse(b("runner").raw.split("\n").find(x=>x.startsWith("SELECTED_PROVIDERS = ")).slice(21))));
check("exact56_unique_providers",selected.length===56&&new Set(selected).size===56);
check("graph_only_selected_keys",same([...Object.keys(manifest.accepted_imports)].sort(),[...selected].sort()));
const visited=new Set();const visit=n=>{if(n==="Std")return;if(visited.has(n))return;if(!Object.hasOwn(manifest.accepted_imports,n))throw Error("unresolved import "+n);visited.add(n);for(const d of manifest.accepted_imports[n])visit(d);};target.source_imports.forEach(visit);
check("all56_and_only56_reachable",visited.size===56&&selected.every(n=>visited.has(n)));
check("topological_provider_order",selected.every((n,i)=>manifest.accepted_imports[n].every(dep=>dep==="Std"||selected.indexOf(dep)<i)));
check("new_target_not_provider_or_graph",!selected.includes(target.module)&&!Object.hasOwn(manifest.accepted_imports,target.module));
check("actual276_not_a_provider",!selected.includes("OneEightLow111FiveThreeTwelveForcedFifteenCore"));
check("222_existing_parts",manifest.objects.reduce((s,x)=>s+x.parts.length,0)===222);
check("122555208_existing_decoded_bytes",manifest.objects.reduce((s,x)=>s+x.expected_object.bytes,0)===122555208);
check("sixty_identity_pin_unchanged",template.physical_custody_sha256===b("identities").pin.sha256&&manifest.physical_custody_sha256===b("identities").pin.sha256);
check("manifest_target_order",same(manifest.target_order,[target.module]));
check("template_target_order",same(template.target_order,[target.module])&&template.maximum_new_targets===1);
check("same_resource_limits",same(template.limits,b("template").doc.limits)&&template.runner_budget_seconds===750);
check("same_zero_provider_execution",same(template.provider_restoration,b("template").doc.provider_restoration));
check("same_failure_export_provenance",same(template.zero_admission_export_provenance,b("template").doc.zero_admission_export_provenance));
check("same_actual_parent273_admission",same(template.required_actual_parent273_admission,b("template").doc.required_actual_parent273_admission));
check("actual_baseline_head_run_job",template.current_executed_baseline.head==="dd33af27f0cfc1ec76ab11c3488c3fb3c8ba799b"&&template.current_executed_baseline.run===52761131745&&template.current_executed_baseline.job===163301857568);
check("actual_baseline_admission",template.current_executed_baseline.admission.git_blob_sha1==="cfbd875dc7629b61d1c88ea4037242e96ac15049"&&b("admission").doc.status==="ADMITTED_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT");
check("actual_baseline_control_peer",template.current_executed_baseline.genuine_control_review.git_blob_sha1==="a76366ab480ba5077a610fbf716da2b23ffb2207");
check("disabled_current_template",template.enabled===false&&template.status==="DISABLED_CURRENT_ROOT_CONTROL_REVIEW_REQUIRED");
for(const key of["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task","deduplication","required_actual_actor","required_current_control_review"]){
 check("fresh_null_"+key,template[key]===null);
}
check("no_current_operative_ledger",template.latest_root_accounting_observation.operative_ledger===false&&template.latest_root_accounting_observation.exact_total_seconds===null&&template.latest_root_accounting_observation.known_lower_bound_seconds===null);
check("current_scope280",template.scope_id==="280core"&&template.current_revision==="280first_native"&&install.scope==="280core");
check("Root_independent_current_reviewer",template.expected_current_control_reviewer==="Actual Root797 independent of current adapter author950");
check("source_actual_imports",same(g("source").raw.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),target.source_imports));
check("audit_actual_import",same(g("audit").raw.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),target.audit_imports));
check("source_two_commands",same(g("source").raw.split("\n").filter(x=>/^#(?:check|print)/.test(x)),target.source_commands)&&target.source_queries.length===2);
check("audit_two_commands",same(g("audit").raw.split("\n").filter(x=>/^#(?:check|print)/.test(x)),target.audit_commands)&&target.audit_queries.length===2);
check("source_pins",target.source_git_sha1===g("source").pin.git_blob_sha1&&same(target.source_pin,[g("source").pin.bytes,g("source").pin.sha256]));
check("audit_pins",target.audit_git_sha1===g("audit").pin.git_blob_sha1&&same(target.audit_pin,[g("audit").pin.bytes,g("audit").pin.sha256]));
check("source_peer_exact",target.source_review_blob===g("source_peer").pin.git_blob_sha1&&template.current_source_peer.git_blob_sha1===g("source_peer").pin.git_blob_sha1);
check("distinct_source_and_peer_publications",target.source_origin_publication==="d90b6c8b1bf0382481ede3a0ae11b312bb409a62"&&target.source_review_publication==="73ea370c4e0b000007875e7845616cd559c672fb");
check("all_source_origins_consistent",same(template.current_source_authority.source_origin,g("source").origin)&&same(template.required_source_publication_binding.source_origin,g("source").origin)&&same(install.actual_source_authority.source_origin,g("source").origin));
check("all_peer_origins_consistent",same(template.current_source_authority.source_review_origin,g("source_peer").origin)&&same(template.required_source_publication_binding.genuine_peer_origin,g("source_peer").origin)&&same(install.actual_source_authority.genuine_peer_origin,g("source_peer").origin));
check("current_peer_counts_retained",template.current_source_authority.source_review_comparisons===175&&template.current_source_authority.source_review_new_scalar_cases===92&&template.current_source_authority.source_review_applicable_scalar_cases===11&&template.current_source_authority.source_review_assessments===16);
check("source_contract_authority_retained",template.current_scope_qualification.whole_parent273===true&&template.current_scope_qualification.same_original_finish===true&&same(template.current_scope_qualification.source_inputs,[22]));
check("exact9_installation_files",install.files.length===9&&new Set(install.files.map(x=>x.path)).size===9);
for(const role of["workflow","runner","disabled_template_not_operative_activation","exact_current_provider_manifest_required_alias"]){
 const name={workflow:"workflow",runner:"runner",disabled_template_not_operative_activation:"template",exact_current_provider_manifest_required_alias:"manifest"}[role];
 check("installation_"+name,install.files.find(x=>x.role===role)?.pin.git_blob_sha1===g(name).pin.git_blob_sha1);
}
check("source_installation_origin",same(install.files.find(x=>x.role==="exact_new_target_source_required_alias").origin,g("source").origin));
check("audit_installation_origin",same(install.files.find(x=>x.role==="exact_full_literal_audit_required_native_alias").origin,g("audit").origin));
check("peer_installation_origin",same(install.files.find(x=>x.role==="exact_genuine_source_peer_required_alias").origin,g("source_peer").origin));
check("native_audit_alias",install.files.find(x=>x.role==="exact_full_literal_audit_required_native_alias").path===paths.packet+"/source/"+paths.module+"Audit.lean.txt");
check("native_source_alias",install.files.find(x=>x.role==="exact_new_target_source_required_alias").path===paths.packet+"/source/"+paths.module+".lean.txt");
check("manifest_required_alias",install.files.some(x=>x.path===paths.packet+"/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"));
check("identities_required_alias",install.files.some(x=>x.path===paths.packet+"/ACCEPTED_OBJECT_IDENTITIES_60.json"&&same(x.pin,b("identities").pin)));
check("standard_required_alias_inherited",install.files.some(x=>x.path===paths.packet+"/STANDARD_LIBRARY_PINS.json"&&x.pin.git_blob_sha1==="126f9d68aa9f8272cb7c16646e0fdd74ff7ca6e6"));
check("independent_control_review_alias_pending",install.required_current_root_review.path===paths.packet+"/CURRENT_CONTROL_REVIEW.json"&&install.required_current_root_review.pin===null);
check("activation_not_an_installation_body",!install.files.some(x=>x.path.endsWith("/ACTIVATION.json"))&&install.future_activation.included_in_preparation===false&&install.future_activation.pin===null);
check("old_ACT_head_preserved",install.original_consumed_activation.preserved_at_head===b("admission").doc.native.head&&install.original_consumed_activation.preparation_must_not_modify===true&&install.original_consumed_activation.pin===null);
check("workflow_only_current_activation_trigger",g("workflow").raw.includes("      - "+paths.packet+"/ACTIVATION.json")&&!g("workflow").raw.includes("hosted276"));
check("runner_packet_current",g("runner").raw.includes('PACKET = "'+paths.packet+'"'));
check("two_workflow_runner_hashes",g("workflow").raw.split(g("runner").pin.sha256).length-1===2);
check("template_hash_bindings",template.approved_runner_sha256===g("runner").pin.sha256&&template.approved_workflow_sha256===g("workflow").pin.sha256);
check("template_manifest_binding",same(template.closed_manifest_pin,[g("manifest").pin.bytes,g("manifest").pin.sha256]));
check("current_headten_use_lower",manifest.current_closure_origins.accepted_headten_authority.theorem==="same_head_ten_lower_reflected_one"&&template.required_added_headten_provider_custody.accepted_headten_source_authority.theorem==="same_head_ten_lower_reflected_one");
const failed=rows.filter(x=>!x.pass);
return{schema:"p196-current-disabled-adapter-comparisons-v1",scope:"280core",method:"Pure JavaScript current DATA comparisons only;no Python,Lean,native,provider payload or inherited suite execution.",total:rows.length,passed:rows.length-failed.length,failed,comparisons:rows};

