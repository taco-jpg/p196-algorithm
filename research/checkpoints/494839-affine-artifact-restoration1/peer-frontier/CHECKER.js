function reviewAffineRestoration(texts, full55Projection, H) {
  const checks=[];
  const add=(id,pass)=>checks.push({id,pass:!!pass});
  const eq=(id,a,b)=>add(id,H.equal(a,b));
  const has=(id,s,part)=>add(id,s.includes(part));
  const get=(sha)=>{if(typeof texts[sha]!=="string")throw Error("Missing exact saved text "+sha);return texts[sha];};
  const doc=(sha)=>JSON.parse(get(sha));
  const ident=(id,raw,p)=>eq(id,H.textPin(raw),{git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
  const refs={
    controller:"5b4090ac5ee947273c6f9811a0480bc3e7b56c04",
    workflow:"4369010824d4d3e7615c746f956d99be07fa0192",
    authority:"34afa18fa2f0f3fe771d1797b5c94b0fa25fb1bf",
    manifest:"0c70712f18d0018742c2ddd9645df0fb57aa8a8a",
    selection:"a0c662e69aef8f47ebc41414fcf08fac5a56153f",
    template:"656972abe2df84d5b9f74a75a97ee80bfcee529a",
    interface:"c4199e9cea2856f163b63f7d4a7582c7c742588a",
    api:"e91b479f741e83f711d3e98e291677f0cc029fd5",
    index:"e5418907a5ef9a18698b4e1ed5e20c9c6901c81b",
    map:"a2fb5f68e72b50a58ecfd57f420f8af7566ea999",
    append:"7eac6fe4f39138879f8e21db34d8ac054baf0981",
    handoff:"7a982f9bd1653294f811d9d708cc0076a9dcf9e7",
    inverse:"7bae43c8347c2132194e64f0fa9deaf0f72e58ef",
    correction:"51090d7ec59f6b41e5f7f073d8af21f296b28c0c"
  };
  const c=get(refs.controller), w=get(refs.workflow), a=doc(refs.authority),
    m=doc(refs.manifest), s=doc(refs.selection), t=doc(refs.template),
    it=doc(refs.interface), api=doc(refs.api), index=doc(refs.index),
    map=doc(refs.map), append=doc(refs.append), handoff=doc(refs.handoff),
    inverse=doc(refs.inverse), corr=doc(refs.correction);
  for(const [name,sha] of Object.entries(refs)) eq("input_git_"+name,H.textPin(get(sha)).git_blob,sha);
  const placements=[...map.entries,...append.entries];
  eq("delivery_path_count",placements.length,40);
  eq("delivery_unique_paths",new Set(placements.map(r=>r.path)).size,40);
  eq("delivery_unique_objects",new Set(placements.map(r=>r.sha)).size,37);
  for(const [i,r] of placements.entries()) {
    eq("delivery_mode_"+i,r.mode,"100644");eq("delivery_kind_"+i,r.type,"blob");
    add("delivery_safe_path_"+i,!r.path.startsWith("/")&&!r.path.split("/").includes(".."));
    if(r.sha===full55Projection.source_pin.git_blob) {
      eq("full55_complete_prior_readback_pin",full55Projection.source_pin,
        {git_blob:r.sha,bytes:r.bytes,sha256:r.sha256});
    } else ident("delivery_full_text_"+i,get(r.sha),{git_blob:r.sha,bytes:r.bytes,sha256:r.sha256});
  }
  eq("append_map_identity",append.map,H.textPin(get(refs.map)));
  eq("no_activation_placement",placements.filter(r=>r.path.endsWith("/ACTIVATE.json")).length,0);
  add("only_checkpoint_and_workflow_placements",placements.every(r=>r.path.startsWith(map.root+"/")||r.path===a.workflow_path));
  for(const k of ["controller","authority","manifest","selection","workflow","template"]) {
    eq("interface_primary_"+k,it.primary[k],H.textPin(get(refs[k])));
    eq("api_primary_"+k,api.primary[k],it.primary[k]);
  }
  for(const k of ["controller","authority","manifest","selection","workflow"])eq("template_"+k,t[k],it.primary[k]);
  eq("template_inert_stage",t.stage_commit,null);
  eq("template_no_retry",t.automatic_retry_allowed,false);
  eq("authority_disabled",a.status,"DISABLED_AWAITING_ROOT_FREEZE");
  eq("authority_unauthorized",a.execution_authorized,false);
  eq("authority_manifest",a.manifest,it.primary.manifest);eq("authority_selection",a.selection,it.primary.selection);
  eq("manifest_selection",m.selection,it.primary.selection);
  eq("root_only_freeze_contract",it.root_freeze_fields,api.root_freeze_fields);
  eq("five_freeze_fields",it.root_freeze_fields.length,5);
  eq("index_whole_inverse",index.whole_inverse,H.textPin(get(refs.inverse)));
  eq("api_whole_inverse",api.whole_inverse,index.whole_inverse);
  eq("interface_whole_inverse",it.whole_inverse,index.whole_inverse);
  for(const d of inverse.documents) {
    ident("inverse_before_"+d.name,d.before_utf8,d.before);
    ident("inverse_after_"+d.name,d.after_utf8,d.after);
    eq("inverse_current_"+d.name,d.after_utf8,get(refs[d.name]));
    let f=d.before_utf8;
    for(const [j,r] of d.regions.entries()){
      eq("inverse_forward_region_"+d.name+"_"+j,f.slice(r.offset,r.offset+r.before.length),r.before);
      f=f.slice(0,r.offset)+r.after+f.slice(r.offset+r.before.length);
    }
    eq("inverse_forward_"+d.name,f,d.after_utf8);
    let b=d.after_utf8;
    for(const [j,r] of [...d.regions].reverse().entries()){
      eq("inverse_reverse_region_"+d.name+"_"+j,b.slice(r.offset,r.offset+r.after.length),r.after);
      b=b.slice(0,r.offset)+r.before+b.slice(r.offset+r.after.length);
    }
    eq("inverse_reverse_"+d.name,b,d.before_utf8);
  }
  for(const d of corr.documents) {
    ident("correction_before_"+d.name,d.before_utf8,d.before);
    ident("correction_after_"+d.name,d.after_utf8,d.after);
    const r=d.region;
    eq("correction_forward_"+d.name,d.before_utf8.slice(0,r.offset)+r.after+d.before_utf8.slice(r.offset+r.before.length),d.after_utf8);
    eq("correction_reverse_"+d.name,d.after_utf8.slice(0,r.offset)+r.before+d.after_utf8.slice(r.offset+r.after.length),d.before_utf8);
    eq("correction_exact_old_region_"+d.name,d.before_utf8.slice(r.offset,r.offset+r.before.length),r.before);
    eq("correction_exact_new_region_"+d.name,d.after_utf8.slice(r.offset,r.offset+r.after.length),r.after);
    eq("correction_current_"+d.name,d.after_utf8,get(d.after.git_blob));
  }
  function span(raw,name,kind="def") {
    const re=new RegExp("^"+kind+" "+name+"(?:\\(|:)","m"),hit=re.exec(raw);
    if(!hit)throw Error("Missing definition "+name);
    const tail=raw.slice(hit.index),lines=tail.split("\n");
    let n=1;while(n<lines.length&&(!lines[n].trim()||/^[ \t]/.test(lines[n])))n++;
    return lines.slice(0,n).join("\n").trimEnd()+"\n";
  }
  const donor=inverse.documents.find(d=>d.name==="controller").before_utf8;
  eq("literal_helper_count",api.reused_functions.length,17);
  for(const r of api.reused_functions) {
    const now=span(c,r.name),old=span(donor,r.name);
    eq("literal_helper_"+r.name,now,old);ident("literal_helper_pin_"+r.name,now,r.exact_body);
    eq("literal_helper_donor_"+r.name,r.donor,inverse.documents[0].before);
  }
  eq("literal_redirect_class",span(c,"SafeRedirect","class"),span(donor,"SafeRedirect","class"));
  for(const [name,pin] of Object.entries(it.components)) {
    ident("component_identity_"+name,get(pin.git_blob),pin);
    has("component_in_controller_"+name,c,get(pin.git_blob));
    eq("api_component_"+name,api.components[name],pin);
  }
  const constant=(raw,name)=>JSON.parse(raw.match(new RegExp("^\\s*"+name+"=(.+)$","m"))[1]);
  eq("controller_authority_constant",constant(c,"AUTHORITY_PIN"),it.primary.authority);
  eq("controller_manifest_constant",constant(c,"MANIFEST_PIN"),it.primary.manifest);
  eq("workflow_controller_constant",constant(w,"CONTROLLER_PIN"),it.primary.controller);
  eq("controller_disabled_constant",constant(c,"PLAN_STATUS"),a.status);
  eq("current_activation_constant",constant(w,"ACTIVATION_PATH"),a.activation_path);
  const act=span(c,"activation_guard"),main=span(c,"main"),emit=span(c,"emit_cloud_files"),
    fin=span(c,"finalize_output_inventory"),copy=span(c,"restore_original_four"),validate=span(c,"validate_inputs");
  has("bootstrap_activation_write",w,'root/"affine-artifact-restoration1-ACTIVATE.json"');
  has("controller_activation_read",act,'/"affine-artifact-restoration1-ACTIVATE.json"');
  has("bootstrap_controller_write",w,'root/"affine-artifact-restoration1-controller.py"');
  has("workflow_controller_execute",w,'run: python3 "$RUNNER_TEMP/affine-artifact-restoration1-controller.py"');
  add("no_stale_guard_activation_paths",!/original-guard[0-9]+-ACTIVATE\.json/.test(c+w));
  has("uppercase_controller_stage",act,'CHECKPOINT_ROOT+"/CONTROLLER.py"');
  add("uppercase_controller_placement",placements.some(r=>r.path===map.root+"/CONTROLLER.py"&&r.sha===refs.controller));
  has("output_directory_controller",c,'"p196-affine-artifact-restoration1-"+os.environ["GITHUB_RUN_ID"]');
  has("output_directory_artifact",w,'path: \u0024{{ runner.temp }}/p196-affine-artifact-restoration1-\u0024{{ github.run_id }}/');
  has("always_artifact_upload",w,"if: always()");
  has("missing_artifact_is_error",w,"if-no-files-found: error");
  for(const [id,str] of Object.entries({
    disabled_gate:'PLAN_STATUS=="ROOT_FROZEN_AFFINE_ARTIFACT_RESTORATION"',
    authorization:'a["execution_authorized"] is True',
    sole_parent:'[p["sha"] for p in commit["parents"]]==[stage]',
    one_added_activation:'len(files)==1 and files[0]["filename"]==ACTIVATION_PATH',
    run_number:'run["run_number"]==a["workflow_run_number"]==1',
    attempt:'os.environ.get("GITHUB_RUN_ATTEMPT")=="1"',
    full_stage_bytes:'check(content_at(path,stage),pin,"Prepared stage "+path)'
  }))has("activation_"+id,act,str);
  for(const [id,str] of Object.entries({
    redirect_https:'if not newurl.startswith("https://")',
    redirect_strip:'nxt.remove_header("Authorization")',
    content_bound:'raw=response.read(maximum+1)',
    exact_bootstrap_object:'assert identity(raw)==CONTROLLER_PIN'
  }))has("workflow_"+id,w,str);
  const expectedCounts={original_objects_copied:4,unchanged_accepted_source_builds_max:1,
    fresh_artifact_import_audits_max:1,named_artifact_audits:5,full_public_type_examples:0,
    new_mathematical_credit:0,new_full_type_credit:0,copied_provider_source_executions:0,
    old_guard_source_type_gate_replays:0};
  for(const [name,d] of Object.entries({authority:a,manifest:m,selection:s,interface:it,api,index}))eq("scope_counts_"+name,d.counts,expectedCounts);
  eq("limits",m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1});
  eq("authority_limits",a.limits,m.limits);eq("authority_runtime",a.runtime,m.runtime);
  eq("exact_archive_allowlist",a.archive,{artifact_id:17802523155,bytes:56254409,sha256:"50d85d3a70f101ae0d3c97620221b8f46e5aa739f83a1e66237f3d6618c73cad"});
  eq("request_contract",m.request_contract,{additional_old_metadata_requests:0,archive_downloads_maximum:1,artifact_id:17802523155,old_run_job_log_requests:0,automatic_retry:false,official_runtime_archive_downloads_maximum:1});
  eq("api_request_contract",api.request_contract,m.request_contract);eq("interface_request_contract",it.request_contract,m.request_contract);
  eq("api_output_contract",api.output_contract,m.output_contract);eq("interface_output_contract",it.output_contract,m.output_contract);
  eq("api_result_schema",api.result_schema,it.result_schema);
  const policy=doc(m.original_policy.git_blob), selected=doc(m.original_selection.git_blob),
    metadata=doc(m.saved_artifact_metadata.git_blob),qual=doc(m.metadata_qualification.git_blob),
    key=doc(m.key_contract.git_blob),report=full55Projection;
  const projected=Object.fromEntries(Object.entries(m.archive).filter(([k])=>!["acquisition_owner","existing_acquisition_state"].includes(k)));
  eq("entire_original_policy_projection",policy.original,projected);
  eq("only_two_policy_annotations",Object.keys(m.archive).length,Object.keys(policy.original).length+2);
  eq("original_runtime_hash",policy.runtime.compiler_sha256,m.runtime.executable.sha256);
  eq("original_toolchain",policy.runtime.toolchain,m.archive.toolchain);
  const art=metadata.artifacts.filter(x=>x.id===17802523155);
  eq("unique_saved_artifact",art.length,1);
  eq("saved_artifact_name",art[0].name,m.archive.artifact_name);
  eq("saved_artifact_size",art[0].size_in_bytes,m.archive.artifact_bytes);
  eq("saved_artifact_digest",art[0].digest,"sha256:"+m.archive.zip_sha256);
  eq("saved_artifact_run",art[0].workflow_run.id,m.archive.run_id);
  eq("saved_artifact_head",art[0].workflow_run.head_sha,m.archive.source_commit);
  eq("saved_artifact_expired",art[0].expired,false);
  eq("saved_artifact_route",art[0].archive_download_url,"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17802523155/zip");
  eq("qualification_complete_metadata",qual.artifact,art[0]);
  eq("qualification_metadata_pin",qual.actual_saved_metadata,m.saved_artifact_metadata);
  eq("qualification_no_additional_metadata",qual.acquisition_accounting.additional_metadata_requests,0);
  eq("full55_pin",report.source_pin,m.full55_report);
  eq("full55_status",report.status,"passed");eq("full55_errors",report.errors,[]);
  eq("full55_commit",report.source_commit,m.full55_source_commit);
  eq("full55_runtime",report.compiler_version,m.runtime.version);
  eq("full55_toolchain",report.toolchain,m.archive.toolchain);
  eq("full55_all_phases",report.phase_statuses,{rules:"passed",build:"passed",kernel_replay:"passed",axioms:"passed"});
  ident("original_key_owner",get(key.source.git_blob),key.source);
  eq("original_key_literal",get(key.source.git_blob).slice(key.start_utf16,key.end_utf16),key.full_literal);
  ident("original_toolchain_text",key.toolchain.text,key.toolchain.pin);
  eq("original_key_toolchain_strip",key.toolchain.text.trim(),m.archive.toolchain);
  eq("original_key_not_replay",key.interpretation.new_replay,false);
  eq("metadata_four_members",m.metadata_members,{"manifest.json":m.archive.manifest_sha256,
    "verification.json":m.archive.report_sha256,"native_replay_ledger_binding.json":m.archive.binding_sha256,
    "kernel-replay-ok.json":m.archive.ledger_sha256});
  eq("four_copy_count",s.copies.length,4);
  eq("four_copy_order",s.copies.map(x=>x.module),[
    "P196.MovingCorridorFlux.Core","P196.Agent102AffineScalar.Agent102RunDefs",
    "P196.Agent102AffineScalar.Agent102AffineArithmetic","P196.PaperAffineRuns.Sums"]);
  const imports=raw=>[...raw.matchAll(/^import\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
  const seen=new Set(["Std","Lean"]);
  for(const [i,r] of s.copies.entries()) {
    ident("copy_source_"+i,get(r.source.git_blob),r.source);
    eq("copy_original_row_"+i,selected[r.module],r.original_qualification);
    eq("copy_original_source_"+i,r.original_qualification.source_sha256,r.source.sha256);
    eq("copy_original_object_"+i,r.original_qualification.object_sha256,r.expected_original_object_sha256);
    eq("copy_original_key_"+i,r.original_qualification.original_stored_kernel_key,r.expected_original_key);
    eq("copy_original_report_"+i,r.original_qualification.original_proof_report_sha256,m.archive.report_sha256);
    eq("copy_literal_imports_"+i,imports(get(r.source.git_blob)),r.imports);
    eq("copy_original_imports_"+i,r.original_qualification.imports,r.imports);
    add("copy_topological_order_"+i,r.imports.every(x=>seen.has(x)));seen.add(r.module);
    eq("copy_full55_source_"+i,report.selected_modules[r.module].source_sha256,r.source.sha256);
    eq("copy_full55_key_"+i,report.selected_modules[r.module].accepted_key,r.expected_original_key);
    const stem="lean/"+r.module.replaceAll(".","/");
    eq("copy_source_member_"+i,r.source_member,stem+".lean");
    eq("copy_object_member_"+i,r.object_member,stem+".olean");
    eq("copy_optional_trace_"+i,r.optional_trace_member,stem+".trace");
    eq("copy_zero_invocations_"+i,r.new_compiler_or_type_invocations,0);
    eq("copy_zero_credit_"+i,r.new_credit,0);
    eq("copy_no_new_compilation_"+i,r.original_qualification.new_compilation,false);
    eq("copy_no_new_replay_"+i,r.original_qualification.new_replay,false);
  }
  const target=s.build_target,audit=s.artifact_audit,guards=get(target.source.git_blob),driver=get(audit.source.git_blob);
  ident("Guards_unchanged_source",guards,target.source);ident("Guards_audit_bytes",driver,audit.source);
  eq("Guards_exact_source",target.source.git_blob,"4b2822c82fc3df7177acdcc8ee001051759ed7c0");
  eq("Guards_original_source_hash",report.selected_modules[target.module].source_sha256,target.source.sha256);
  eq("Guards_historical_key",report.selected_modules[target.module].accepted_key,target.original_accepted_key);
  eq("Guards_source_body_changes",target.source_body_changes,0);
  eq("Guards_missing_original_object",target.original_object_identity,null);
  eq("Guards_no_fallback",s.saved_guards_binary_route,null);
  eq("Guards_import_cone",imports(guards),["P196.PaperAffineRuns.Sums"]);
  eq("Guards_source_audits",target.audits,[]);
  eq("Guards_role",target.role,"dependency_cache_rebuild");
  eq("Guards_authority_source",a.source_identity,target.source);
  eq("Guards_authority_audit",a.fresh_artifact_audit_driver,audit.source);
  const names=[...guards.matchAll(/^theorem\s+([A-Za-z_][A-Za-z_0-9]*)/gm)].map(x=>"PaperAffineDynamics."+x[1]);
  eq("Guards_five_names",names,audit.audits);eq("Guards_name_count",names.length,5);
  eq("Guards_exact_import_audit",driver,"import "+target.module+"\n\n"+names.map(x=>"#print axioms "+x).join("\n")+"\n");
  eq("Guards_zero_types",audit.public_type_count,0);eq("Guards_zero_fields",audit.structure_field_count,0);
  eq("Guards_no_examples",(driver.match(/^\s*example\b/gm)||[]).length,0);
  for(const [id,str] of Object.entries({
    one_acquisition:'require(ARCHIVE_DOWNLOAD_ATTEMPTS==0',
    count_before_request:'ARCHIVE_DOWNLOAD_ATTEMPTS+=1',
    fixed_url:'"/actions/artifacts/17802523155/zip"',
    exact_zip:'raw_archive=archive.read_bytes();check(raw_archive,pin,"Original ZIP")',
    unique_members:'len(names)==len(set(names))',
    bounded_expansion:'sum(v.file_size for v in infos)<=m["archive_limits"]["maximum_total_uncompressed_bytes"]',
    no_absolute_path:'not p.is_absolute() and ".." not in p.parts',
    canonical_path:'str(p)==name.rstrip("/")',
    regular_types:'(mode&0o170000) in (0,0o100000,0o040000)',
    no_encryption:'not info.flag_bits&1',
    bounded_complete_read:'len(raw)==info.file_size<=limit and stream.read(1)==b""',
    metadata_hash:'require(sha(raw)==wanted,"Pinned original metadata "+name)',
    original_complete:'manifest["source_closure_complete"] and manifest["object_closure_complete"]',
    untouched_ledger:'binding["entries_created_or_modified"] is False',
    original_selected_acceptance:'all(ledger.get(module)==key for module,key in accepted.items())',
    exact_original_rows:'pins["dependency_modules"]==289',
    selected_file_allowlist:'name in allowed and name not in entries',
    preserve_optional_trace:'(target["optional_trace_member"] in by_name)',
    exact_source_pair:'source==get_blob(target["source"])',
    exact_object_sha:'sha(obj)==target["expected_original_object_sha256"]',
    original_key_begin:'h=hashlib.sha256(pins["toolchain"].encode());h.update(obj)',
    optional_trace_bytes:'if trace is not None:h.update(trace)',
    original_key_end:'h.hexdigest()==target["expected_original_key"]==ledger.get(module)',
    verify_all_before_install:'require(len(pending)==4,"All four originals verified before installation")',
    no_overwrite:'require(not destination.exists(),"No dependency overwrite")',
    readonly:'destination.chmod(0o444)',
    exact_install_readback:'check(destination.read_bytes(),identity(raw),"Exact installed original member")',
    retained_originals:'evidence=OUT/"restored_originals"/relative',
    source_type_zero:'"source_or_type_invocations":0',
    ledger_zero:'"ledger_entries_created_or_modified":False'
  }))has("copy_semantics_"+id,copy,str);
  eq("only_one_artifact_download_call",(copy.match(/\bdownload\(/g)||[]).length,1);
  add("no_provider_process_call",!/\b(?:invoke_original_guard|import_type_audit|subprocess|Popen)\s*\(/.test(copy));
  eq("archive_limits",m.archive_limits,{maximum_members:8192,maximum_member_bytes:268435456,maximum_total_uncompressed_bytes:4294967296,maximum_selected_object_bytes:67108864});
  for(const [id,str] of Object.entries({
    call_copy:'restored=restore_original_four(m,s,imports)',
    one_source_call:'receipt=invoke_original_guard(target,m["limits"],lean,imports,0)',
    source_PASS_gate:'if receipt["status"]=="PASS":',
    exact_fresh_install:'install_fresh_object(target,receipt,imports,0)',
    audit_call:'audit_receipt=import_type_audit(audit,m["limits"],lean,imports,"fresh_guards_audit")',
    audit_PASS_gate:'if audit_receipt["status"]=="PASS":',
    ready_object:'fresh=receipt["candidate_object"]',
    source_failure_audit_block:'"FRESH_ARTIFACT_AUDIT_UNINVOKED.json"',
    missing_original_kept:'"original_object_identity":None',
    no_old_key_claim:'"fresh_object_original_key_equality_claimed":False',
    new_theorem_zero:'"new_mathematical_credit":0',
    new_type_zero:'"new_full_public_type_credit":0',
    failure_nonzero:'if fresh is None:raise RuntimeError("Fresh Guards artifact did not qualify; no retry")',
    original_after_check:'"Original dependency unchanged after Guards"'
  }))has("main_semantics_"+id,main,str);
  eq("one_current_source_invocation_site",(main.match(/\binvoke_original_guard\(/g)||[]).length,1);
  eq("one_current_audit_invocation_site",(main.match(/\bimport_type_audit\(/g)||[]).length,1);
  add("copy_precedes_fresh_build",main.indexOf("restore_original_four(")<main.indexOf("invoke_original_guard("));
  for(const [id,str] of Object.entries({
    only_zip_omission:'if name=="original_history289.zip":',
    actual_zip_pin:'current=identity(raw)',
    no_false_expected_identity:'"identity_matches_expected":exact',
    no_new_object_omission:'"new_source_object_omission":False',
    bounded_cloud:'require(CLOUD_ZLIB_BYTES+len(compressed)<=maximum',
    full_file_marker:'print("P196_CLOUD_FILE "',
    full_chunk_marker:'print("P196_CLOUD_CHUNK "'
  }))has("emission_"+id,emit,str);
  has("inventory_only_zip_policy",fin,'"cloud_payload_required":name!="original_history289.zip"');
  has("inventory_all_actual_pins",fin,'"path":name,"pin":identity(raw)');
  has("inventory_self_excluded",fin,'"inventory_self_excluded":True');
  has("inventory_actual_attempts",fin,'"archive_download_attempts":ARCHIVE_DOWNLOAD_ATTEMPTS');
  has("process_evidence_start",span(c,"invoke_original_guard"),'"PROCESS_STARTED.json"');
  has("audit_stdout_retained",span(c,"import_type_audit"),'"STDOUT.txt"');
  has("audit_stderr_retained",span(c,"import_type_audit"),'"STDERR.txt"');
  const tail=c.slice(c.lastIndexOf('if __name__'));
  has("failure_traceback_retained",tail,"traceback.format_exc()");
  has("final_inventory_unconditional",tail,"finalize_output_inventory()");
  has("final_cloud_unconditional",tail,"emit_cloud_files(OUT)");
  has("exit_code_preserved",tail,"sys.exit(");
  const authorChecks=doc(api.validation.checks.git_blob);
  eq("author_count_bound",authorChecks.comparisons,137);eq("author_no_open_findings",authorChecks.findings,0);
  eq("author_subject_execution_zero",api.validation.controller_or_helper_execution,0);
  eq("author_endpoint_acquisition_zero",api.validation.archive_or_original_endpoint_acquisition,0);
  eq("author_AST_unclaimed",api.validation.python_ast_parse,"NOT_EXECUTED_NO_EXECUTION_ENVIRONMENT");
  eq("delivery_handoff_primary",handoff.primary,it.primary);
  eq("delivery_handoff_api",handoff.api,H.textPin(get(refs.api)));
  eq("delivery_handoff_interface",handoff.interface,H.textPin(get(refs.interface)));

  eq("index_primary_complete",index.primary,it.primary);
  eq("index_api_exact",index.api,H.textPin(get(refs.api)));
  eq("index_interface_exact",index.interface,H.textPin(get(refs.interface)));
  eq("api_original_rows",api.selectedOriginals||api.selected_originals,s.copies.map(r=>({
    module:r.module,source:r.source,imports:r.imports,object_sha256:r.expected_original_object_sha256,
    original_accepted_key:r.expected_original_key,source_member:r.source_member,
    object_member:r.object_member,optional_trace_member:r.optional_trace_member,
    original_scope:r.original_qualification})));
  eq("api_fresh_target",api.fresh_dependency_build.target,s.build_target);
  eq("api_fresh_audit",api.fresh_dependency_build.import_only_named_audit,s.artifact_audit);
  eq("api_fresh_original_identity",api.fresh_dependency_build.original_object_identity,null);
  eq("api_old_key_no_equality",api.fresh_dependency_build.old_key_preserved_without_equality_claim,true);
  eq("api_new_theorem_credit",api.fresh_dependency_build.new_mathematical_credit,0);
  eq("api_new_type_credit",api.fresh_dependency_build.new_full_public_type_credit,0);
  const publishedReadback=doc("2f8ffb2ab16ae17cf988931fe107e02a99cd4742");
  eq("author_delivery_placements",publishedReadback.placements,map.entries.length);
  eq("author_delivery_unique_blobs",publishedReadback.unique_blobs,new Set(map.entries.map(r=>r.sha)).size);
  eq("author_readback_no_archive_acquisition",publishedReadback.original_archive_or_object_acquisitions,0);
  for(const [i,r] of publishedReadback.rows.entries()){
    eq("author_readback_success_"+i,r.pass,true);
    add("author_readback_pin_in_map_"+i,map.entries.some(e=>H.equal(r.pin,{git_blob:e.sha,bytes:e.bytes,sha256:e.sha256})));
  }

  return {schema:"P196_AFFINE_ARTIFACT_RESTORATION_DISTINCT_STATIC_CHECKS_V1",
    comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,
    execution:{subject_python:0,controller:0,source:0,import_audit:0,archive:0,original_endpoint:0,ref:0},
    qualification:"The full55 report was completely fetched and identity-checked once, then reduced to the separately preserved projection. No archive/body/native evaluation occurs in this checker."};
}
