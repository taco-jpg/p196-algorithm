function validateRemaining45RecoveryMetadata(bundle, fixed) {
  const checks = [];
  const canonical = v => Array.isArray(v) ? v.map(canonical) : v && typeof v === "object" ? Object.fromEntries(Object.keys(v).sort().map(k => [k, canonical(v[k])])) : v;
  const eq = (a,b) => JSON.stringify(canonical(a)) === JSON.stringify(canonical(b));
  const check = (name,condition,detail=null) => checks.push({name,pass:condition===true,...(detail===null?{}:{detail})});
  const doc = name => bundle.documents[name]?.data;
  const ident = name => bundle.documents[name]?.pin;
  const inp=fixed.inputs, plan=fixed.source_plan, intake=fixed.intake_plan;
  const state=doc("RECOVERY_STATE.json"), manifest=doc("recovered-objects/manifest.json"), api=doc("PUBLICATION_API_QUALIFICATION.json");
  const index=doc("ZIP_INDEX.json"), records=doc("REPORT_FILES.json"), archive=doc("ARCHIVE_VERIFIED.json"), retained=doc("ARCHIVE_RETENTION.json");
  for (const [n,v] of Object.entries({state,manifest,api,index,records,archive,retained})) check("required."+n,!!v&&typeof v==="object");
  if(checks.some(x=>!x.pass)) return {status:"FAIL",checks,failed:checks.filter(x=>!x.pass)};
  const modules=inp.selected_objects.map(x=>x.module);
  check("fixed.two",modules.length===2);
  check("fixed.original_completed_count",inp.original.completed_count===2&&inp.original.completed_audits===8);
  check("fixed.current_transfer",intake.run_id!==null&&intake.job_id!==null&&intake.root_transfer!==null&&intake.attempt===1);
  check("state.schema",state.schema==="p196.remaining45.hosted-publication-recovery.v1");
  check("state.status",state.status==="TWO_ORIGINAL_OBJECTS_VERIFIED_PUBLICATION_RECOVERY_ONLY"&&state.phase==="COMPLETE");
  for(const [k,v] of Object.entries({
    operation_id:plan.operation_id,guard_label:intake.guard,recovery_source_commit:intake.candidate,
    recovery_run_id:intake.run_id,recovery_attempt:1,original_run_id:inp.original.run,
    original_job_id:inp.original.job,original_attempt:1,original_candidate:inp.original.candidate,
    original_receipt:inp.original.receipt,plan_sha256:intake.source_control_plan.sha256,
    artifact_id:plan.artifact.id,artifact_sha256:plan.artifact.sha256,original_native_gate_status:"failed",
    original_native_completed_targets:2,original_native_completed_audits:8,original_failed_target_index:2,
    original_blocked_targets:42,original_publication_exit_code:1,original_hosted_publication_synthesized:false,
    archive_download_invocations:1,extraction_invocations:1,inherited_member_bodies_opened:0,
    compiler_calls:0,checker_calls:0,audit_calls:0,restoration_calls:0,solver_calls:0,ref_actions:0,
    publication_helper_main_invocations:0,reporter_invocations:0,publication_envelope_bind_invocations:1,
    corrected_caller_validation_invocations:1,publication_api_new_target_invocations:2,
    carrier_roundtrip_decode_invocations:0,accepted_context:null
  })) check("state."+k,eq(state[k],v),{actual:state[k],expected:v});
  for(const [k,v] of Object.entries({original_master:inp.master,original_caller:inp.caller,original_envelope:inp.envelope})) check("state."+k,eq(state[k],v));
  const prior={state:inp.closed_state,log:1,carrier:0,decode:0,permanently_closed:true};
  check("state.prior_original_custody",eq(state.prior_original_custody,prior));
  check("state.recovered_order",eq(Object.keys(state.recovered||{}),modules));
  check("state.member_counters",eq(state.member_open_invocations,Object.fromEntries(modules.map(n=>[n,1]))));
  check("state.time_order",typeof state.started_unix==="number"&&typeof state.completed_unix==="number"&&state.completed_unix>=state.started_unix);
  const expectedArchive={bytes:plan.artifact.size_in_bytes,sha256:plan.artifact.sha256};
  check("archive.identity",eq(archive,expectedArchive));
  check("archive.state",eq(state.archive_verified,expectedArchive));
  const download=doc("DOWNLOAD_ENTERED.json");
  check("download.reservation",eq(download,{invocations:1,artifact_id:plan.artifact.id,sha256:plan.artifact.sha256,bytes:plan.artifact.size_in_bytes,plan_sha256:intake.source_control_plan.sha256}));
  for(const [k,v] of Object.entries({archive_present:true,retained:true,artifact_id:plan.artifact.id,expected_bytes:plan.artifact.size_in_bytes,expected_sha256:plan.artifact.sha256,verified:true,member_bodies_opened_by_retention:0,provider_downloads_added:0,cache_materializations_added:0,actual_bytes:plan.artifact.size_in_bytes,actual_sha256:plan.artifact.sha256})) check("retention."+k,eq(retained[k],v));
  check("zip.index_status",index.status==="CENTRAL_DIRECTORY_ONLY"&&index.inherited_member_bodies_opened===0);
  const entries=index.entries||[];
  check("zip.entry_count",Array.isArray(entries)&&entries.length===index.entry_count&&entries.length<=20000);
  const names=entries.map(x=>x.name);
  check("zip.unique",new Set(names).size===names.length);
  for(let n=0;n<names.length;n++) {
    const name=names[n], stripped=typeof name==="string"?name.replace(/\/$/,""):"";
    check("zip.safe."+n,typeof name==="string"&&name.length>0&&!name.includes("\\")&&!name.includes("\0")&&!name.startsWith("/")&&stripped.length>0&&stripped.split("/").every(p=>p!==""&&p!=="."&&p!==".."));
  }
  check("zip.selected_names",eq(index.selected,inp.selected_objects.map(x=>x.archive_member)));
  check("manifest.schema_status",manifest.schema==="p196.original-zip-byte-recovery.v1"&&manifest.status===state.status);
  for(const [k,v] of Object.entries({original_run:inp.original.run,original_job:inp.original.job,original_attempt:1,original_candidate:inp.original.candidate,original_receipt:inp.original.receipt,original_master:inp.master,original_caller:inp.caller,original_envelope:inp.envelope,artifact:plan.artifact,recovery_source_commit:intake.candidate,recovery_run_id:intake.run_id,recovery_attempt:1,plan_sha256:intake.source_control_plan.sha256,guard_label:intake.guard,prior_original_custody:prior,recovered:state.recovered,original_publication_exit_code:1,original_hosted_publication_synthesized:false,publication_original_api:inp.publication_original_api,publication_recovery_api:inp.publication_recovery_api,publication_control_delta:inp.publication_control_delta,compiler_or_replay_invoked:false,reporter_invocations:0,new_mathematical_credit:false,carrier_roundtrip_decode_invocations:0,accepted_context:null})) check("manifest."+k,eq(manifest[k],v));
  check("api.status",api.status==="PASS_UNCHANGED_NEW_TARGET_AND_EXACT81_CALLER_VALIDATION");
  for(const [k,v] of Object.entries({original_api:inp.publication_original_api,recovery_api:inp.publication_recovery_api,existing_envelope:inp.envelope,existing_envelope_replaced:false,selected_original_targets:2,original_endpoint_audits:8,helper_main_invocations:0,reporter_invocations:0,encoder_invocations:0,compiler_calls:0,replay_calls:0,audit_calls:0,original_publication_exit_code:1,original_hosted_publication_synthesized:false})) check("api."+k,eq(api[k],v));
  check("api.result_order",Array.isArray(api.results)&&eq(api.results.map(x=>x.module),modules));
  check("api.envelope_reservation",eq(doc("ENVELOPE_BIND_ENTERED.json"),{original_api:inp.publication_original_api,recovery_api:inp.publication_recovery_api,existing_envelope:inp.envelope,invocations:1,existing_envelope_replaced:false,reporter_invocations:0}));
  check("api.caller_reservation",eq(doc("CALLER_VALIDATION_ENTERED.json"),{recovery_api:inp.publication_recovery_api,invocations:1,selected_count:45,endpoint_count:81,original_helper_count_literal:84}));
  check("report.flags",records.original_archive_retained_privately===true&&records.signed_url_published===false&&records.separate_archive_retention_artifact_planned===true);
  const rf=records.files||[], byPath=new Map(rf.map(x=>[x.path,x]));
  check("report.unique",Array.isArray(rf)&&byPath.size===rf.length);
  for(const row of rf){
    const observed=bundle.tree_rows.find(x=>x.path===row.path);
    check("report.path."+row.path,!!observed&&observed.sha===row.blob&&observed.type==="blob"&&observed.mode==="100644");
    const p=ident(row.path);
    if(p) check("report.identity."+row.path,p.blob===row.blob&&p.sha256===row.sha256&&p.bytes===row.bytes);
  }
  check("report.complete",eq([...byPath.keys()].sort(),bundle.tree_rows.filter(x=>x.path!=="REPORT_FILES.json"&&x.type==="blob").map(x=>x.path).sort()));
  let totalBytes=0;
  for(const [n,item] of inp.selected_objects.entries()){
    const sideName="recovered-objects/objects/"+item.module+".json",side=doc(sideName),z=entries.find(x=>x.name===item.archive_member);
    check("target."+n+".sidecar",!!side&&eq(side,state.recovered[item.module]));
    check("target."+n+".zip",!!z);
    if(!side||!z)continue;
    totalBytes+=side.object_bytes;
    for(const [k,v] of Object.entries({module:item.module,index:item.index,original_run_id:inp.original.run,original_job_id:inp.original.job,original_attempt:1,original_source_commit:inp.original.candidate,original_member:item.archive_member,artifact_id:plan.artifact.id,archive_sha256:plan.artifact.sha256,object_sha256:item.object_sha256,source_sha256:item.source.sha256,source_blob:item.source.blob,source_bytes:item.source.bytes,encoding:"gzip-mtime0-base64-lines",compression_level:9,original_hash_verified:true,zip_crc_verified:true,member_open_invocations:1,carrier_roundtrip_decode_invocations:0,compiler_or_replay_invoked:false,new_mathematical_credit:false})) check("target."+n+"."+k,eq(side[k],v));
    check("target."+n+".object_size",Number.isInteger(side.object_bytes)&&side.object_bytes>0&&side.object_bytes<=33554432&&side.object_bytes===z.file_size);
    check("target."+n+".object_blob",/^[0-9a-f]{40}$/.test(side.object_blob||""));
    check("target."+n+".crc",Number.isInteger(side.zip_crc32)&&side.zip_crc32>=0&&side.zip_crc32<=0xffffffff&&side.zip_crc32===z.CRC);
    check("target."+n+".zip_type",!z.name.endsWith("/")&&[0,0x8000].includes(((z.external_attr>>>16)&0xffff)&0xf000)&&!(z.flag_bits&1)&&[0,8].includes(z.compress_type));
    check("target."+n+".zip_bounds",Number.isInteger(z.compress_size)&&z.compress_size>0&&Number.isInteger(z.header_offset)&&z.header_offset>=0&&z.header_offset<plan.artifact.size_in_bytes);
    check("target."+n+".gzip_identity",Number.isInteger(side.gzip_bytes)&&side.gzip_bytes>0&&side.gzip_bytes<=33554432*2&&/^[0-9a-f]{64}$/.test(side.gzip_sha256||""));
    const expectedSource="recovered-objects/sources/"+item.module+".lean", expectedCarrier="recovered-objects/objects/"+item.module+".olean.gz.b64";
    check("target."+n+".source_file",eq(side.source_file,{path:expectedSource,bytes:item.source.bytes,sha256:item.source.sha256,blob:item.source.blob}));
    check("target."+n+".source_record",eq(side.source_file,byPath.get(expectedSource)));
    check("target."+n+".encoded_file",side.encoded_object_file?.path===expectedCarrier&&side.encoded_object_file.bytes>0&&side.encoded_object_file.bytes<=67108864&&/^[0-9a-f]{64}$/.test(side.encoded_object_file.sha256||"")&&/^[0-9a-f]{40}$/.test(side.encoded_object_file.blob||""));
    check("target."+n+".encoded_record",eq(side.encoded_object_file,byPath.get(expectedCarrier)));
    check("target."+n+".member_reservation",eq(doc("MEMBER_"+n+"_ENTERED.json"),{module:item.module,member:item.archive_member,invocations:1,original_object_sha256:item.object_sha256,central_directory_bytes:side.object_bytes}));
    check("target."+n+".api_reservation",eq(doc("API_"+n+"_ENTERED.json"),{module:item.module,function:"new_target",invocations:1,helper_main_invocations:0,compiler_calls:0}));
    const original=fixed.original_master.targets[item.module],r=api.results?.[n];
    check("target."+n+".native_passed",original?.status==="passed"&&original.stage==="complete"&&original.object_sha256===item.object_sha256&&eq(original.endpoints,item.endpoints));
    check("target."+n+".api_result",eq(r,{module:item.module,kind:"new_target_already_verified",selector:["targets",item.module],axioms:original.axioms,object_sha256:item.object_sha256,object_bytes:side.object_bytes}));
  }
  check("selected.aggregate_bound",totalBytes>0&&totalBytes<=67108864);
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196.remaining45.recovery-metadata-validation.v1",status:failed.length?"FAIL":"PASS_EXACT_TWO_ORIGINALS_ELIGIBLE_FOR_BYTE_INTAKE",checks,counts:{total:checks.length,passed:checks.length-failed.length,failed:failed.length},failed,eligible_targets:failed.length?[]:modules,accepted_targets:0,original_body_or_decoder_calls:0,qualification:"Metadata qualification only. Original encoded carriers and decoded object bytes remain subject to separately reserved exclusive custody."};
}
