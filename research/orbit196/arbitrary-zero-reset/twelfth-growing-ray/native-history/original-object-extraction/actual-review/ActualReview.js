function reviewA0Original5971DataActual(I,U){
  const checks=[];
  const require=(name,condition,detail)=>{checks.push({name,pass:!!condition,...(detail===undefined?{}:{detail})});if(!condition)throw new Error("A0 DATA actual review: "+name);};
  const canonical=x=>x===null||typeof x!=="object"?x:Array.isArray(x)?x.map(canonical):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]));
  const equal=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
  const same=(name,a,b)=>require(name,equal(a,b));
  const fixed={
    controller:"f3694858478a6836297d13db065a5a48bbfdba8f",
    spec:"cfc7d7581a9dc48986d5e6d9ddd80f12d8147b7c",
    projection:"67db8151bcff92742e73b82007151a961f7929a8",
    selected_source:"83c8c006dca051780069838832fac7f66665802c",
    active:"b41ce066ab512887c3d65fde94383f323b9ef13c",
    source_approval:"e1eabebed9d5996134ad3c1a9f93ee6ed0a25a2f",
    clearance:"45921011af0142be8abd622567dfc92a0fe8689f",
    terminal_metadata:"fef76144019ed6fae9e715a78ac35fd23710f252",
    whole_log:"2df23d03e4843a8221adf5e0bdfc1c1d9fe935b8",
    generic_result:"e30eeb41a4ed6da492251a94004762845a064454",
    receipt:"77e5e5eaccef58e3fe89f8f159990890ea3acd4d"
  };
  const originals={};
  for(const [role,git] of Object.entries(fixed)){
    const w=I.bodies[role];require("complete saved body "+role,!!w&&typeof w.body==="string");
    const rec=U.rawIdentity(U.utf8Encode(w.body,8*1024*1024));U.assertIdentity(rec,w.record);
    require("exact saved identity "+role,rec.computed_git_blob===git);
    originals[role]=rec;
  }
  const S=JSON.parse(I.bodies.spec.body),P=JSON.parse(I.bodies.projection.body),A=JSON.parse(I.bodies.active.body);
  const M=U.parseLosslessJSON(I.bodies.terminal_metadata.body).value;
  const D=JSON.parse(I.bodies.generic_result.body);
  const X={source_commit:"a64b7e4c1d9e8cd5f03517c629f28798cc9ca391",base_commit:"5e6f4c168f32083a67ec5661983cd251679e83b5",run_id:52203186145,job_id:161429505588,attempt:1};
  same("exact current execution",I.execution,X);
  require("active base and selected controller/spec",A.base_commit===X.base_commit&&A.controller_git_blob===fixed.controller&&A.spec_git_blob===fixed.spec);
  require("active Root authority pins",A.root_host_review===fixed.source_approval&&A.fresh_carrier_clearance===fixed.clearance);
  require("terminal run",M.run.id===X.run_id&&M.run.run_attempt===X.attempt&&M.run.head_sha===X.source_commit&&M.run.event==="push"&&M.run.status==="completed"&&M.run.conclusion==="success");
  require("exact workflow and branch",M.run.name===S.workflow.name&&M.run.path===S.workflow.active_path&&M.run.head_branch===S.branch);
  require("one terminal current job",Array.isArray(M.jobs.jobs)&&M.jobs.jobs.length===1);
  const job=M.jobs.jobs[0];
  require("current job success",job.id===X.job_id&&job.run_id===X.run_id&&job.name===S.workflow.job_name&&job.status==="completed"&&job.conclusion==="success");
  require("all observed job steps success",Array.isArray(job.steps)&&job.steps.length>0&&job.steps.every(s=>s.status==="completed"&&s.conclusion==="success"));
  for(const name of ["Verify exact DATA scope and separate first-intake authority","Recover original admitted bytes without native execution","Preserve whole-wrapper custody and honest partial DATA evidence","Upload DATA-only original custody"])require("required step "+name,job.steps.filter(s=>s.name===name&&s.conclusion==="success").length===1);
  require("saved decoder complete",D.schema==="p196-original18-native-raw-decoder-result-v1"&&D.status==="COMPLETE_HASH_JOINED_EXPORTED_MEMBERS");
  same("decoder original whole LOG",D.original_log,originals.whole_log);
  for(const k of ["errors","incomplete_transfers","missing_members","empty_members"])same("decoder "+k,D[k],[]);
  require("decoder exact three files",Array.isArray(D.files)&&D.files.length===3&&D.file_count===3&&D.begin_records===3&&D.complete_records===3);
  require("decoder has no native or provider authority",D.native_acceptance===false&&D.provider_requests===0&&D.archive_requests===0&&D.native_actions===0);
  const sourceMember="selected/"+S.target.source_path,objectMember="selected/"+S.target.object_path,receiptMember="receipts/data-extraction.json";
  same("exact raw member set",D.files.map(f=>f.member).sort(),[sourceMember,objectMember,receiptMember].sort());
  const raw={},rawRecords={};let rawBytes=0;
  for(const f of D.files){
    const bytes=U.decodeCanonicalBase64(f.base64);
    require("canonical raw representation "+f.member,U.encodeCanonicalBase64(bytes)===f.base64);
    const rec=U.rawIdentity(bytes);U.assertIdentity(rec,f.record);
    require("raw file cap "+f.member,rec.bytes<=S.raw_export.small_input_bytes);
    raw[f.member]=bytes;rawRecords[f.member]=rec;rawBytes+=rec.bytes;
  }
  require("complete raw aggregate",rawBytes===D.raw_bytes&&rawBytes<=S.raw_export.aggregate_raw_bytes);
  same("exact admitted source bytes",rawRecords[sourceMember],S.target.source);
  same("exact admitted original object bytes",rawRecords[objectMember],S.target.object);
  require("source body equals fixed accepted source",U.utf8Decode(raw[sourceMember])===I.bodies.selected_source.body);
  same("separately retained receipt identity",rawRecords[receiptMember],originals.receipt);
  const receiptText=U.utf8Decode(raw[receiptMember]);
  require("whole saved receipt body",receiptText===I.bodies.receipt.body&&rawRecords[receiptMember].bytes<=S.raw_export.receipt_max_bytes);
  // This receipt already contains published numeric-tag objects. Do not use parseLosslessJSON here.
  const R=JSON.parse(receiptText),tags=[];let numericCount=0;
  function visit(v,path){
    if(typeof v==="number"){numericCount++;require("safe ordinary receipt integer "+path,Number.isSafeInteger(v)&&!Object.is(v,-0));return;}
    if(v===null||typeof v!=="object")return;
    if(Object.prototype.hasOwnProperty.call(v,"$p196_json_number")){
      same("exact tagged epoch keys "+path,Object.keys(v).sort(),["$p196_json_number","source"]);
      require("valid unsafe integer tag "+path,v.$p196_json_number==="unsafe-integer"&&typeof v.source==="string"&&/^-?(?:0|[1-9][0-9]*)$/.test(v.source)&&v.source!=="-0"&&v.source.length<=32);
      const n=BigInt(v.source);require("tag value is genuinely outside safe integer range "+path,n>9007199254740991n||n< -9007199254740991n);
      tags.push({path,kind:v.$p196_json_number,source:v.source});return;
    }
    for(const k of Object.keys(v))visit(v[k],path?path+"."+k:k);
  }
  visit(R,"");
  require("receipt uses ASCII canonical worker JSON",/^[\x00-\x7f]*$/.test(receiptText)&&(JSON.stringify(canonical(R),null,2)+"\n")===receiptText);
  // The exact canonical round-trip also rejects duplicate keys, rounded raw numbers, exponent forms and negative zero.
  require("exact four retained unsafe epoch tags",tags.length===4&&tags.every(t=>t.path.startsWith("original_selected_epoch_records.")));
  const receiptKeys=["schema","status","current_execution","parent_execution","target","original_wrapper_artifact","whole_wrapper_record","primary_binding_record","selected_upload_root","object_admission_record","object_admission_peer_record","accepted_projection_record","original_outer_custody_record","original_final_stage_record","original_selected_epoch_records","accepted_selected_byte_records","recovered_project_records","parent_original_records","whole_wrapper_authenticated","full_primary_and_all_leaf_identities_authenticated","complete_pair_authenticated_before_export","expected_original_payload_files","expected_original_regular_files","request_counts","request_counts_qualification","whole_wrapper_copies","physical_inner_archive_copies","historical_archive_extractions","runtime_installations","other_project_files_written","project_object_rebuilds","native_processes","provider_log_requests","historical_archive_endpoint_requests","new_mathematical_credit","ilean_requested","ilean_synthesized","original_epoch_qualification","failure","partial_files_are_diagnostic_only"];
  same("exact emitted receipt field set",Object.keys(R).sort(),receiptKeys.sort());
  require("authenticated pair receipt status",R.schema==="p196-a0-original5971-data-extraction-v1"&&R.status==="AUTHENTICATED_ORIGINAL_ADMITTED_SOURCE_AND_OLEAN_DATA_ONLY");
  same("receipt current execution",R.current_execution,X);
  same("distinct literal parent execution",R.parent_execution,Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt","terminal_outcome"].map(k=>[k,S.parent[k]])));
  require("current and parent are distinct",R.parent_execution.source_commit!==X.source_commit&&R.parent_execution.run_id!==X.run_id);
  same("target full source/object pins",R.target,S.target);
  same("original wrapper artifact",R.original_wrapper_artifact,S.parent.artifact);
  same("original complete binding pin",R.primary_binding_record,S.parent.primary_binding_record);
  require("whole wrapper attested byte identity",R.whole_wrapper_record.bytes===S.parent.artifact.bytes&&R.whole_wrapper_record.sha256===S.parent.artifact.sha256&&/^[0-9a-f]{40}$/.test(R.whole_wrapper_record.computed_git_blob));
  for(const [field,role] of [["object_admission_record","admission"],["object_admission_peer_record","independent_admission"],["accepted_projection_record","projection"],["original_outer_custody_record","outer_custody"]])same("literal accepted authority "+field,R[field],S.fixed_files[role].record);
  same("literal accepted final-stage pin",R.original_final_stage_record,P.original_final_stage_record);
  const selectedPaths=[S.target.source_path,S.target.object_path];
  same("complete unchanged original selected epochs",R.original_selected_epoch_records,Object.fromEntries(selectedPaths.map(k=>[k,P.complete_original_final_epoch[k]])));
  same("exact selected byte projection",R.accepted_selected_byte_records,Object.fromEntries(selectedPaths.map(k=>[k,P.reusable_context[k]])));
  same("exact recovered pair records",R.recovered_project_records,{[sourceMember]:S.target.source,[objectMember]:S.target.object});
  same("request counts",R.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1});
  require("complete original parent inventory attestation",R.expected_original_payload_files===406&&R.expected_original_regular_files===407&&R.whole_wrapper_authenticated===true&&R.full_primary_and_all_leaf_identities_authenticated===true&&R.complete_pair_authenticated_before_export===true);
  require("single whole wrapper and selected namespace",R.whole_wrapper_copies===1&&S.primary_intake.allowed_upload_roots.includes(R.selected_upload_root));
  for(const k of ["physical_inner_archive_copies","historical_archive_extractions","runtime_installations","other_project_files_written","project_object_rebuilds","native_processes","provider_log_requests","historical_archive_endpoint_requests","new_mathematical_credit"])require("zero operation "+k,R[k]===0);
  require("no synthesized or partial pair",R.ilean_requested===false&&R.ilean_synthesized===false&&R.partial_files_are_diagnostic_only===false&&R.failure===null);
  same("original epoch qualification",R.original_epoch_qualification,"Complete published original tagged epoch fields are retained; restored physical file epochs are not substituted.");
  same("request counter qualification",R.request_counts_qualification,"Entry intents are recorded before each call; a failed or interrupted call is never claimed as a completed transfer.");
  same("three retained original receipt roles",Object.keys(R.parent_original_records).sort(),[S.producer.source_preflight_member,S.producer.host_result_member,S.producer.current_jobs_member].sort());
  for(const v of Object.values(R.parent_original_records))require("complete attested original receipt pin",Number.isSafeInteger(v.bytes)&&v.bytes>0&&/^[0-9a-f]{40}$/.test(v.computed_git_blob)&&/^[0-9a-f]{64}$/.test(v.sha256));
  const lines=I.bodies.whole_log.body.split(/\r?\n/);
  function markers(prefix){
    const out=[];
    for(let i=0;i<lines.length;i++){
      const m=/^([0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}(?:\.[0-9]+)?Z) (.*)$/.exec(lines[i]);
      if(m&&m[2].startsWith(prefix)){const text=m[2].slice(prefix.length);const parsed=U.parseLosslessJSON(text);require("unambiguous numeric marker "+prefix,parsed.statistics.tagged_numbers===0);out.push({line:i+1,timestamp:m[1],raw_line:lines[i],value:parsed.value});}
    }return out;
  }
  const source=markers("A0_ORIGINAL5971_DATA_SOURCE "),exp=markers("A0_ORIGINAL5971_DATA_EXPORT "),cust=markers("A0_ORIGINAL5971_DATA_CUSTODY ");
  require("two actual preflight markers",source.length===2);
  require("one export and custody marker",exp.length===1&&cust.length===1);
  require("no DATA failure marker",markers("A0_ORIGINAL5971_DATA_FAILURE ").length===0&&markers("A0_ORIGINAL5971_DATA_EARLY_FAILURE ").length===0);
  for(const m of source){const v=m.value;require("source marker current execution",v.source_commit===X.source_commit&&v.base_commit===X.base_commit&&v.run_id===X.run_id&&v.attempt===X.attempt);require("source marker exact scope",v.schema==="p196-a0-original5971-data-source-gate-v1"&&v.status==="EXACT_DATA_ONLY_SOURCE_GATE_PASSED"&&v.source_files===14&&v.selected_project_files===2&&v.provider_requests_before_source_gate===0&&v.native_processes===0);require("genuine observed disk bound",Number.isSafeInteger(v.observed_free_bytes_before_intake)&&v.minimum_free_bytes_before_intake===S.limits.minimum_free_bytes_before_intake&&v.observed_free_bytes_before_intake>=v.minimum_free_bytes_before_intake);}
  const E=exp[0].value,C=cust[0].value;
  require("export current execution",E.current_source_commit===X.source_commit&&E.run_id===X.run_id&&E.job_id===X.job_id&&E.attempt===X.attempt);
  require("export complete three files",E.schema==="p196-a0-original5971-data-export-report-v1"&&E.complete_count===3&&E.all_expected_files_complete===true&&E.complete_pair_authenticated===true&&E.failure===null&&E.native_processes===0&&E.new_mathematical_credit===0);
  same("export actual receipt pin",E.data_receipt_record,rawRecords[receiptMember]);
  require("custody string execution fields",C.source_commit===X.source_commit&&C.run_id===String(X.run_id)&&C.attempt===String(X.attempt));
  require("complete current output custody marker",C.schema==="p196-a0-original5971-data-complete-custody-v1"&&C.status==="COMPLETE_DATA_CUSTODY_INVENTORY"&&C.whole_wrapper_authenticated===true&&C.data_pair_authenticated===true&&C.three_original_raw_exports_complete===true&&C.custody_errors===0&&C.native_processes===0&&C.physical_inner_archive_copies===0&&C.new_mathematical_credit===0);
  same("custody request count agrees",C.request_counts,R.request_counts);
  require("finite current output inventory",Number.isSafeInteger(C.payload_files)&&C.payload_files>0&&C.regular_files===C.payload_files+1&&C.regular_files<=S.limits.collection_file_limit&&Number.isSafeInteger(C.payload_bytes)&&C.payload_bytes>0&&C.payload_bytes<=S.limits.collection_total_bytes);
  require("actual marker order",source[0].line<source[1].line&&source[1].line<exp[0].line&&exp[0].line<cust[0].line);
  require("one new current artifact",Array.isArray(M.artifacts.artifacts)&&M.artifacts.artifacts.length===1);
  const artifact=M.artifacts.artifacts[0];
  require("current output artifact metadata",artifact.id===18012218386&&artifact.name==="a0-original5971-data-52203186145-1"&&artifact.size_in_bytes===1312244511&&artifact.digest==="sha256:fc8265404c45091f5cee3327ad7199719036951e2fda27ca0a9671d9a10619ad"&&artifact.expired===false&&artifact.size_in_bytes<=S.limits.collection_total_bytes);
  require("current output artifact execution",artifact.workflow_run.id===X.run_id&&artifact.workflow_run.head_sha===X.source_commit&&artifact.workflow_run.head_branch===S.branch&&artifact.id!==S.parent.artifact.id);
  return {schema:"p196-a0-original5971-independent-data-actual-checks-v1",status:"PASS_EXACT_ORIGINAL_PAIR_BYTES_AND_SOURCE_BOUND_DATA_RECEIPT",execution:X,terminal_outcome:"SUCCESS",original_records:originals,raw_records:rawRecords,raw_bytes:rawBytes,receipt_numeric_validation:{ordinary_safe_integers:numericCount,exact_tags:tags,canonical_worker_JSON_roundtrip:true,receipt_parseLosslessJSON_invocations:0},original_selected_epoch_records:R.original_selected_epoch_records,request_counts:R.request_counts,markers:{source,export:exp[0],custody:cust[0]},current_output_artifact:{id:artifact.id,name:artifact.name,bytes:artifact.size_in_bytes,sha256:artifact.digest.slice(7),payload_body_held:false,binding_record:C.binding_record,binding_body_held:false},custody_verdict:{selected_pair_bytes_independently_hashed:true,raw_receipt_bytes_independently_hashed:true,whole_parent_archive_independently_downloaded_or_hashed:false,whole_parent_archive_authentication:"SOURCE_BOUND_PRODUCER_ATTESTATION",all406_parent_leaves:"SOURCE_BOUND_PRODUCER_ATTESTATION_NOT_LOCAL_INDEPENDENT_MEMBER_CUSTODY",current_output_archive_held:false,new_native_calls:0,new_mathematical_credit:0},checks,check_count:checks.length};
}
