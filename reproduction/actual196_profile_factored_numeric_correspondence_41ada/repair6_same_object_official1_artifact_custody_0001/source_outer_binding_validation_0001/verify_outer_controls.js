function verifyFactoredOfficialArtifactOuterControls(i, identify) {
  const checks=[];
  const normalize=x=>Array.isArray(x)?x.map(normalize):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,normalize(x[k])])):x;
  const equal=(a,b)=>JSON.stringify(normalize(a))===JSON.stringify(normalize(b));
  const check=(id,a,e)=>checks.push({id,pass:equal(a,e),actual:a,expected:e});
  const need=(id,v)=>check(id,!!v,true);
  const pin=p=>i.file_pins[p];
  const m=JSON.parse(i.manifest_raw),q=JSON.parse(i.request_raw),c=JSON.parse(i.contract_raw);
  const selectors=JSON.parse(i.selectors_raw),parser=JSON.parse(i.parser_contract_raw),gates=JSON.parse(i.gates_raw);
  const mp=identify(i.manifest_raw), qp=identify(i.request_raw);
  check("outer/package",m.package,c.package);
  check("outer/manifest_exclusions",m.excluded_self_describing_paths,["source_manifest.json","review_request.json"]);
  check("outer/request_manifest_pin",q.source_manifest,{path:"source_manifest.json",...mp});
  check("outer/manifest_size_bound",mp.bytes<=2097152,true);
  check("outer/request_size_bound",qp.bytes<=2097152,true);
  check("outer/manifest_count",m.file_count,m.files.length);
  const expectedPaths=Object.keys(i.file_pins).sort();
  check("outer/manifest_path_coverage",m.files.map(x=>x.path).sort(),expectedPaths);
  check("outer/path_uniqueness",new Set(m.files.map(x=>x.path)).size,m.files.length);
  for(const row of m.files){
    const expected=pin(row.path);
    check("outer/pin/"+row.path,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},expected);
    need("outer/file_shape/"+row.path,typeof row.path==="string"&&!row.path.startsWith("/")&&!row.path.includes("\\")&&!row.path.split("/").some(x=>x===".."||x==="."||x==="")&&row.mode==="100644"&&Number.isSafeInteger(row.bytes)&&row.bytes>0&&row.bytes<=2097152&&/^[0-9a-f]{40}$/.test(row.git_blob)&&/^[0-9a-f]{64}$/.test(row.sha256));
  }
  for(const path of ["collect_custody.py","contract.json","selection.json","workflow.yml","parse_compact_manifest.js"])need("outer/critical_member/"+path,m.files.some(x=>x.path===path));
  check("adoption/status",i.root_review.status,"PASS_INERT_PROGRAM_AND_SELECTION_DELTA_ONLY");
  check("adoption/completed_count",i.root_review.checks,211);
  check("adoption/failure_count",i.root_review.failures,0);
  check("adoption/checkpoint",i.root_review.input_commit,"568432ae806385ef86764e5ebd390c373eb4bc29");
  for(const[path,p]of Object.entries(i.root_review.accepted_current_raw_pins))check("adoption/current_final_file/"+path,pin(path),p);
  check("adoption/replays",i.old_checks_replayed,0);
  const expected={
    status:c.required_review_status,source_manifest_sha256:mp.sha256,
    collector_sha256:pin("collect_custody.py").sha256,contract_sha256:pin("contract.json").sha256,
    selection_sha256:pin("selection.json").sha256,workflow_sha256:pin("workflow.yml").sha256,
    manifest_parser_sha256:pin("parse_compact_manifest.js").sha256,
    original_source_commit:c.original.source_commit,original_run_id:c.original.run_id,
    original_job_id:c.original.job_id,original_attempt:1,artifact_id:c.artifact.id,
    artifact_bytes:c.artifact.size_in_bytes,artifact_sha256:c.artifact.digest.slice(7),
    old_log_scope_closed:true,old_log_requests:1,old_raw_log_bodies:0,
    old_log_decoder_invocations:0,archive_requests_before_activation:0,archive_request_limit:1,
    selected_member_count:43,held_copy_before_zip:true,blob_only_writes:true,ref_writes:0,
    subject_calls:0,full_kernel_acceptance:false,source_only:true
  };
  check("consumers/static_key_set",Object.keys(q.required_review_fields).sort(),Object.keys(expected).sort());
  for(const[k,v]of Object.entries(expected))check("consumers/"+k,q.required_review_fields[k],v);
  check("consumers/required_status",q.required_status,c.required_review_status);
  check("consumers/required_count",q.required_field_count,28);
  check("consumers/ordered_names",q.all_consumed_fields,selectors.consumed_field_names);
  check("consumers/complete_names",q.all_consumed_fields.slice().sort(),Object.keys(expected).concat(["reviewed_commit"]).sort());
  check("consumers/dynamic_fields",Object.keys(q.required_dynamic_fields),["reviewed_commit"]);
  check("consumers/dynamic_commit_requirement",q.required_dynamic_fields.reviewed_commit,"The exact immutable commit containing this current source packet; the collector rejects null or a placeholder.");
  check("consumers/no_concrete_review_claim",q.independent_review_pending,true);
  check("consumers/no_activation",q.activation_authorized,false);
  for(const row of q.critical_sources)check("consumers/critical_pin/"+row.path,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},pin(row.path));
  check("parser/current_contract",parser.future_binding_template.contract,pin("contract.json"));
  check("parser/current_selection",parser.future_binding_template.selection,pin("selection.json"));
  check("parser/current_source",parser.source,pin("parse_compact_manifest.js"));
  check("parser/actual_invocations",parser.actual_parser_invocations,0);
  check("parser/future_result",parser.actual_result,null);
  check("gates/current_workflow_path",gates.root_must_install_exact_workflow.to,c.workflow_path);
  check("gates/current_branch",gates.root_reservation_template.branch,c.branch);
  check("gates/current_artifact",gates.root_reservation_template.artifact_id,c.artifact.id);
  check("gates/current_artifact_hash",gates.root_reservation_template.artifact_sha256,c.artifact.digest.slice(7));
  check("gates/current_artifact_bytes",gates.root_reservation_template.artifact_bytes,c.artifact.size_in_bytes);
  for(const k of ["reviewed_source_commit","source_manifest_sha256"])check("gates/unbound/"+k,gates.activation_dispatch_template[k],null);
  for(const k of ["candidate_commit","run_id","job_id","attempt"])check("gates/future/"+k,gates.future_actual[k],null);
  check("gates/not_activated",gates.current_execution_authorized,false);
  check("gates/no_activation_files",expectedPaths.filter(p=>["activation_dispatch.json","root_acquisition_reservation.json"].includes(p)),[]);
  check("outer/no_collector_calls",i.collector_calls,0);
  check("outer/no_parser_calls",i.parser_calls,0);
  check("outer/no_archive_calls",i.archive_requests,0);
  check("outer/no_original_calls",i.original_requests,0);
  check("outer/no_subject_calls",i.subject_calls,0);
  return {schema:"p196.factored6.official_artifact.outer_control_checks.v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,manifest:mp,request:qp,adopted_root_checks:211,adopted_checks_replayed:0,collector_calls:0,parser_calls:0,archive_requests:0,original_requests:0,subject_calls:0};
}
