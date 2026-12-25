function validateAccepted444Preparation(c,h) {
  const checks=[];
  function check(name,ok) { checks.push({name,passed:!!ok}); if(!ok)throw Error(name); }
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pin=(a,b)=>!!a&&!!b&&a.sha256===b.sha256&&a.bytes===b.bytes;
  const fields=["module","source_sha256","object_sha256","imports"];
  const tuple=r=>fields.map(k=>r[k]);
  check("adapter_source_hash",h.sha256(c.adapter)===c.adapter_sha256);
  check("config_exact_source_hash",h.sha256(c.config_text)===c.config_sha256);
  check("config_source_pointer",c.adapter.includes('CONFIG_SHA = "'+c.config_sha256+'"'));
  check("core_exact_source_hash",h.sha256(c.core_text)===c.config.core444_sha256);
  check("bindings_exact_source_hash",h.sha256(c.bindings_text)===c.config.preserved_original_bindings_sha256);
  check("exact444_count",c.core.pairs.length===444&&c.root_pairs.length===444);
  check("exact439_ordered_prefix",same(c.core.pairs.slice(0,439).map(tuple),c.prior_core.pairs.map(tuple)));
  const root=new Map(c.root_pairs.map(r=>[r.module,r])),seen=new Set();
  for(const row of c.core.pairs) {
    check("root_tuple:"+row.module,root.has(row.module)&&same(tuple(row),tuple(root.get(row.module))));
    check("unique_topological_imports:"+row.module,!seen.has(row.module)&&row.imports.every(d=>!d.startsWith("P196.")||seen.has(d)));
    seen.add(row.module);
  }
  check("exact5_append",same(c.core.pairs.slice(439).map(r=>r.module),c.config.cohort.passed));
  check("original_partition",same(c.config.cohort.failed,c.gate.failed_modules)&&same(c.config.cohort.blocked,c.gate.blocked_modules)&&c.config.cohort.passed.length===5&&c.config.cohort.failed.length===9&&c.config.cohort.blocked.length===22);
  check("original_limits_and_credit",c.gate.accepted_object_pairs_unchanged===439&&c.gate.accepted_dependency_compilations_in_this_gate===0&&c.gate.accepted_dependency_replays===0&&c.gate.new_objects_checked===5&&c.gate.endpoint_audits_checked===11&&c.gate.status==="FAILED_INDIVIDUAL_RESULTS_PRESERVED");
  check("prior698_count",Object.keys(c.config.prior439_files).length===698&&c.prior_publication.files.length===698);
  for(const row of c.prior_publication.files) {
    check("prior_publication:"+row.relative_path,pin(c.config.prior439_files[row.relative_path],{sha256:row.sha256,bytes:row.bytes}));
    check("actual_prior_archive:"+row.relative_path,pin(c.current["published_intake/"+row.relative_path],c.config.prior439_files[row.relative_path]));
  }
  check("history4119_count",Object.keys(c.config.prior_history_members).length===4119&&same(c.config.prior_history_members,c.prior_history));
  for(const [name,p] of Object.entries(c.prior_config.prior_history_members))check("prior_history_unchanged:"+name,pin(c.prior_history[name],p));
  for(const [name,p] of Object.entries(c.prior_config.cohort.files))check("prior439_current_history:"+name,pin(c.prior_history["prior_completion29/"+name],p));
  check("current944_count",Object.keys(c.current).length===944);
  check("current162_alias_count",Object.keys(c.config.cohort.files).length===162);
  for(const [name,p] of Object.entries(c.config.cohort.files)) {
    check("current_alias:"+name,pin(c.current[p.member],p));
    check("safe_alias:"+name,!name.startsWith("/")&&!name.split("/").includes("..")&&!name.includes("\\"));
  }
  check("expected842_count",Object.keys(c.expected_published).length===842);
  for(const [name,p] of Object.entries(c.expected_published))check("original_publication:"+name,pin(c.current[name],p));
  for(const [name,p] of Object.entries(c.original_receipt_pins))check("original_full_receipt_pin:"+name,pin(c.current[name],p));
  check("original19_receipts",Object.keys(c.original_receipt_pins).length===19&&c.report.stdout_receipts_matched===19);
  const roots=new Set(c.manifest.targets.map(r=>r.module));
  for(const row of c.manifest.targets)for(const dep of row.imports)roots.delete(dep);
  check("actual_registry_roots3",roots.size===3&&same([...roots].sort(),[...c.config.new_registry_roots].sort()));
  check("original_source36_68",c.manifest.targets.length===36&&c.manifest.targets.reduce((n,r)=>n+r.endpoints.length,0)===68);
  check("source_revision2",c.source_binding.source_frozen_revision===2&&c.source_binding.frozen_file_count===117&&c.source_binding.sole_parent===true&&c.source_binding.new_registry_roots.length===3&&c.source_binding.accepted_direct_dependencies.length===24);
  check("source_scope_and_context",same(c.config.source_scope,c.manifest.scope)&&same(c.config.accepted_context,c.manifest.accepted_context));
  check("aggregate_projection",same(c.aggregate.source_bindings,c.manifest.targets.map(r=>Object.assign(Object.fromEntries(["module","source_sha256","source_utf8_bytes","imports","endpoints"].map(k=>[k,r[k]])),{scope:r.provenance.scope}))));
  check("actual_hosted_static",c.actual_static.status==="PASS_HOSTED_STATIC_SOURCE_CONTROL_AND_INTERFACE"&&c.actual_static.input_files===824&&c.actual_static.source_files===117&&c.actual_static.intake_files===698&&c.actual_static.accepted_pairs===439&&c.actual_static.new_modules===36&&c.actual_static.endpoints===68&&c.actual_static.proof_execution===false);
  check("actual_peer_contract",same(c.config.peer_review_contract,c.peer_review)&&c.peer_review.fixed_scope.accepted_pairs===439&&c.peer_review.fixed_scope.execution_pins===824&&c.peer_review.validation.positive_all_passed===true&&c.peer_review.original_acceptance.whole_original_gate_passed===false);
  check("supplemental24_plus_origin",c.peer_binding.files.length===24&&Object.keys(c.config.supplemental_git_files).length===25&&Object.keys(c.supplement_origin.files).length===24&&c.supplement_origin.archive_members===false);
  for(const row of c.peer_binding.files)check("supplemental_git_pin:"+row.relative_path,pin(c.config.supplemental_git_files["supplemental_git_evidence/completion30-peer-review-20261224/"+row.relative_path],{sha256:row.sha256,bytes:row.utf8_bytes}));
  const oldParser=c.prior_adapter.match(/^PARSER_RELATIVE = "([^"]+)"$/m)[1];
  check("parser_relative_prefix_only",c.adapter.includes('PARSER_RELATIVE = "prior439/'+oldParser+'"'));
  check("current_root_evidence_filename",c.adapter.includes('"intake_reuse444.py":sha(__file__)')&&!c.adapter.includes('"intake_reuse439.py":sha(__file__)'));
  const extract=(s,name)=>s.match(new RegExp("^def "+name+"\\([\\s\\S]*?(?=^def |^if __name__)","m"))[0];
  const normalized=c.prior_adapter.replace(/439/g,"__NEW444__").replace(/426/g,"439").replace(/__NEW444__/g,"444").replace(/completion29/g,"__COMP30__").replace(/completion28/g,"completion29").replace(/__COMP30__/g,"completion30").replace(/Completion29/g,"Completion30").replace(/original29/g,"original30").replaceAll("completion30_original_bindings.json","original_completion30_bindings.json");
  for(const name of ["check_context","prepare","read_intake","main"])check("unchanged_mechanism:"+name,extract(c.adapter,name)===extract(normalized,name));
  check("no_unfilled_draft_pins",!/__CONFIG|__PRIOR|__COHORT/.test(c.adapter));
  check("metadata_report_only",c.report.status==="PASS_EXACT_ORIGINAL_ARCHIVE_METADATA_RECOVERY_ONLY"&&c.report.full_archive_sha256_verified&&c.report.original439_manifest_projection_matches&&c.report.accepted_rows_calls===0&&c.report.intake_calls===0&&c.report.prepare_calls===0&&c.report.read_intake_calls===0&&c.report.compiler_calls===0&&c.report.checker_calls===0&&c.report.object_member_reads===0&&c.report.new_mathematical_credit===false);
  check("original_failed_blocked_excluded",c.config.cohort.failed.concat(c.config.cohort.blocked).every(n=>!seen.has(n)));
  return {schema:"p196-accepted444-author-cloud-data-validation/v1",status:"PASS_CLOUD_SOURCE_DATA_AND_ORIGINAL_METADATA_RUNTIME_PENDING",check_count:checks.length,all_passed:checks.every(r=>r.passed),checks,python_ast_executed:false,adapter_imported:false,accepted_rows_calls:0,prepare_calls:0,read_intake_calls:0,compiler_calls:0,checker_calls:0,object_reads:0,new_archive_downloads:0,new_acceptance:false};
}
