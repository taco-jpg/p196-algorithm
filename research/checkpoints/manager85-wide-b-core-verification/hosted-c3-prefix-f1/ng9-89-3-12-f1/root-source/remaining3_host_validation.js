// DATA-only remaining3 hosted admission predicates. No host or native entry point.
function prefix83HostAdmission(r,e,c,K,identity,data,s,H,canon,need) {
 const hash=x=>H.sha256(H.utf8(x)),eq=(a,b)=>canon(a)===canon(b),root=identity.root;
 const parentPath="original83-host-admission/host-admission.json",pairPath="ng9-prefix6/BYTE_RESTORATION_RECEIPT.json";
 const parent=s.values[parentPath],h=s.values["host-admission/host-admission.json"],pairs=s.values[pairPath];
 const baseline=K.ORIGINAL83_BASELINE_MANIFEST;
 need(baseline&&hash(canon(baseline))==="85975fd3c774999b2484d78794ab0a11756bc31ad57644a4597972a09732cbea"&&baseline.activation_enabled===false,"literal original inactive83 baseline manifest");
 const oldK={...K,INACTIVE_MANIFEST_SHA:"85975fd3c774999b2484d78794ab0a11756bc31ad57644a4597972a09732cbea",CONTROLLER_SHA:"e7a5e33a88dd3f47c0a9f017291b2ecad1a5c4d6bd2920f742a396456ceaacc1",NATIVE_SCOPE_SHA:"9328008714bacdd0e8cbd0e2533ba60c68c70b42040b979f010037f6d9a31af9"};
 prefix83OriginalParentAdmission(r,e,baseline,oldK,identity,data,s,H,canon,need);
 need(h.schema==="manager231-ng9-remaining3-current-host-admission-v1"&&h.status==="EXACT89_ORIGINAL_PAIRS_READY_NO_NATIVE"&&h.native_calls===0&&h.old_compilations===0&&h.old_replays===0&&h.new_proof_acceptance===false&&h.canonical_keys_created===false,"current89 admission performs DATA operations only");
 need(h.inactive_manifest_sha256===K.INACTIVE_MANIFEST_SHA&&h.controller_sha256===K.CONTROLLER_SHA&&h.native_scope_sha256===K.NATIVE_SCOPE_SHA&&h.accepted_input_count===89&&eq(h.accepted_imports,c.accepted_imports),"current89 manifest/controller/complete ordered rows");
 need(eq(c.accepted_imports.slice(0,83),baseline.accepted_imports)&&eq(parent.accepted_imports,baseline.accepted_imports)&&hash(canon(c.accepted_imports))===K.ACCEPTED89_ROWS_SHA,"unchanged first83 and exact full89 row digest");
 need(h.original83_metadata_sha256===K.ORIGINAL83_METADATA_SHA&&h.original83_rows_sha256===K.ACCEPTED83_ROWS_SHA&&h.original95_selected_count===77&&h.delta6_selected_count===6&&h.ng9_prefix6_selected_count===6,"77 plus old6 plus separately checked new6");
 need(h.checked_ng9_acceptance_event===8492&&h.checked_ng9_acceptance_sha256==="ef130c517b41534d33c3e99557281bf5c0692662ebf4502305dbaaabffcbea61"&&h.independent_ng9_result_sha256==="eac882f0905cba9d456ea0567c2f0b366fddb7c3296b1e91c3ba1eb22c54c2c7","genuine original six-pair acceptance and actual result");
 const exactPin=path=>({path:root+"/"+path,bytes:s.byPath.get(path).bytes,sha256:s.byPath.get(path).sha256});
 need(eq(h.original83_host_admission,exactPin(parentPath))&&eq(h.ng9_prefix6_materialization,exactPin(pairPath)),"full original83 and six-pair materialization bodies are present and bound");
 need(h.inputs_root===root+"/host-admission/inputs"&&h.ng9_prefix6_directory===root+"/ng9-prefix6"&&pairs.destination===h.ng9_prefix6_directory,"exact current owned donor paths");
 need(eq(h.host_identity,parent.host_identity)&&eq(h.actual_hosted_run,parent.actual_hosted_run)&&eq(h.actual_hosted_run,identity.actualDataRun)&&eq(data.result.source_context,identity.actualDataRun),"new89 and original83 belong to this same actual host/source/run/attempt");
 const rows=c.accepted_imports.slice(83),targets=baseline.targets.slice(0,6);
 need(rows.length===6&&targets.length===6&&rows.every((row,i)=>row.module===targets[i].module&&row.acceptance_kind==="CHECKED_SCOPED_NG9_ORIGINAL_PAIR_NOT_REPROVED"&&row.checked_acceptance_event===8492&&row.checked_acceptance_sha256===h.checked_ng9_acceptance_sha256&&row.independent_terminal_result_sha256===h.independent_ng9_result_sha256&&row.canonical_kernel_key===null&&row.accepted_kernel_key_provenance===null&&row.trace_sha256===null),"exact six scoped pairs; no fabricated canonical key or trace");
 const expectedPairs=[];
 for(let i=0;i<6;i++){
  const row=rows[i],t=targets[i];
  for(const kind of ["source","object"])expectedPairs.push({path:row[kind+"_path"],bytes:row[kind+"_bytes"],sha256:row[kind+"_sha256"],kind,module:row.module});
  expectedPairs.push({path:t.audit_path,bytes:t.audit_bytes,sha256:t.audit_sha256,kind:"audit",module:row.module});
 }
 need(pairs.schema==="manager231-ng9-original-pair-byte-materialization-v1"&&pairs.status==="EXACT_BYTES_RESTORED_NO_NATIVE_NO_ACCEPTANCE"&&eq(pairs.carrier,{bytes:6951335,sha256:"689e61a44e7b3065dd84071c07c6f2bc19d82d2d3d3b1078f27b2a4e3a3f41df"})&&pairs.pair_count===6&&pairs.original_frames_recovered===118,"complete original six-pair carrier restored exactly");
 need(pairs.native_calls===0&&pairs.provider_acquisitions===0&&pairs.Library_transfers===0&&pairs.accepted_new_count===0&&pairs.root_checked_event===null&&pairs.independent_terminal_result===null&&pairs.new_canonical_kernel_key===null&&pairs.new_trace_sha256===null,"byte restoration makes no acceptance or canonical claim");
 need(eq(pairs.files,expectedPairs)&&new Set(pairs.files.map(x=>x.path)).size===18,"all twelve original pair files and six full audits");
 const expected=c.accepted_imports.flatMap(row=>["source","object"].map(kind=>({path:row[kind+"_path"],bytes:row[kind+"_bytes"],sha256:row[kind+"_sha256"]}))).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 need(expected.length===178&&new Set(expected.map(x=>x.path)).size===178&&eq(h.source_object_files,expected),"all178 exact current source/object identities");
 need(h.runtime_root===c.runtime_root&&h.runtime_receipt_sha256===K.RUNTIME_RECEIPT_SHA&&eq(h.runtime_validation,parent.runtime_validation)&&eq(h.selected_targets,c.targets),"same unchanged runtime and remaining three full targets");
 need(eq(h.delta6_original_traces,parent.delta6_original_traces)&&eq(h.delta6_original_traces,c.delta6_trace_records)&&h.traces_inside_native_project===false&&h.source_object_files.every(x=>!x.path.endsWith(".trace")),"old delta6 traces remain outside native project");
 return h;
}
