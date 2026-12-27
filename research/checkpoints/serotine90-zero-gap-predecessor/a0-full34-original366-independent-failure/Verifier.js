/* Independent review of the complete saved original366 pre-native failure.
   No author verifier, LOG protocol decoder, provider, archive, Lean or ref operation is called. */
function reviewOriginal366PreNativeFailure(I,U){
 const checks=[];
 const require=(v,m)=>{if(!v)throw Error("Independent366: "+m);checks.push(m);};
 const eq=(a,b,m)=>require(U.equalLosslessValues(a,b),m);
 const pin=r=>{require(r&&Number.isSafeInteger(r.bytes)&&r.bytes>=0&&/^[0-9a-f]{64}$/.test(r.sha256),"Complete byte identity");const g=r.computed_git_blob||r.git_blob;require(/^[0-9a-f]{40}$/.test(g)&&(!r.git_blob||!r.computed_git_blob||r.git_blob===r.computed_git_blob),"Consistent Git identity");return{bytes:r.bytes,computed_git_blob:g,sha256:r.sha256};};
 const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const bound=(a,b,m)=>{U.assertIdentity(pin(a),pin(b),m);checks.push(m);};
 const text=(w,label)=>{require(w&&typeof w.body==="string",label+" complete raw body");bound(id(w.body),w.record,label+" exact bytes");return w.body;};
 const original=(w,label)=>U.parseLosslessJSON(text(w,label)).value;
 const authored=(w,label)=>JSON.parse(text(w,label));
 require(I.schema==="p196-original366-independent-failure-input-v1","Exact diagnostic input schema");
 text(I.utility,"Fixed byte utility");require(pin(I.utility.record).computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa","Exact utility pin");
 require(Object.values(I.operations).every(x=>x===0),"No provider/archive/native/ref/author replay/decoder action");
 const B=authored(I.root_provenance_input,"Complete saved Root provenance input"),R=authored(I.root_diagnostic_result,"Saved Root diagnostic85 result");
 require(pin(I.root_provenance_input.record).computed_git_blob==="d275f5eb3795f628d8029012b471e0ac7db62743"&&pin(I.root_diagnostic_result.record).computed_git_blob==="7577b545983bf56af1dfa47cce3d74ada8744f76","Exact supplied Root wrappers");
 const expected={source_commit:"704aed58f7515882ed5e4aaf40f57780d2729947",base_commit:"ffe10c631ec287a70afdfac223895ebdcddbdc49",run_id:52101848951,job_id:161104443219,attempt:1,terminal_outcome:"FAILURE"};
 for(const[k,v]of Object.entries(expected)){eq(B.execution[k],v,"Root input current "+k);eq(R.execution[k],v,"Root result current "+k);eq(I.execution[k],v,"Independent current "+k);}
 const fixed={log:"ad54c91322093260b9d61fddb03673cd65fecd97",jobs:"3863abc8b99b42485ecc3d8346d15148c204353c",run:"287b551e8c1edb4d4634388caba31fe1dcbb2b98",artifacts:"533212da59a3ad5146ceead01201c76c12f713ab",host:"e6ba04880bc55518bbc2355fae5b8d9a1977a492",spec:"d5ba308d58939c82181c8f953b77e2a52179533f",workflow:"9235667cdf321f797558b417beb310f14a71c6b2",activation:"b9160b15b3ec7fd2ac263f0cfc4925229a978f66",source_review:"04f1727445e2128b1f91990fb009fcae6b25f2d4",clearance:"de7df0ae9eb6fc88123cc9a425a12b32b450fef6",native_controller:"ca84f90bdde5de381222acac8453315bcfb59194",raw_exporter:"690777b2d99c3ea6284581dbe5f4f1c423d58e91"};
 for(const[k,g]of Object.entries(fixed)){text(B[k],"Original or source "+k);require(pin(B[k].record).computed_git_blob===g,"Pinned "+k);}
 const log=B.log.body,host=B.host.body,workflow=B.workflow.body,exporter=B.raw_exporter.body;
 require(pin(B.log.record).bytes===76806,"Complete76806-byte original LOG");
 const jobs=original(B.jobs,"Original terminal job metadata"),run=original(B.run,"Original terminal run metadata"),arts=original(B.artifacts,"Original artifact metadata");
 const spec=original(B.spec,"Frozen failed host spec"),active=original(B.activation,"Genuine activation");
 const sourceReview=authored(B.source_review,"Authored Root source review"),clearance=authored(B.clearance,"Authored sole-intake clearance");
 const scope=original(I.native_scope,"Frozen native scope"),selector=text(I.selector,"Frozen optional selector");
 require(pin(I.native_scope.record).computed_git_blob==="59c84b3332703973dd03c252a837763a04d724b5"&&pin(I.selector.record).computed_git_blob==="bcea0fbdf3240ea9eec8af1d7d44ac4aaf63e9dc","Unchanged component scope and selector");
 require(jobs.total_count===1&&jobs.jobs.length===1,"Sole terminal job");
 const job=jobs.jobs[0];
 require(job.id===expected.job_id&&job.run_id===expected.run_id&&job.run_attempt===1&&job.head_sha===expected.source_commit&&job.status==="completed"&&job.conclusion==="failure","Exact failed actual366 job");
 require(run.id===expected.run_id&&run.run_attempt===1&&run.head_sha===expected.source_commit&&run.status==="completed"&&run.conclusion==="failure"&&run.event==="push","Exact failed actual366 run");
 require(job.workflow_name===spec.workflow.name&&job.name===spec.workflow.job_name&&run.name===spec.workflow.name&&run.path===spec.workflow.active_path&&job.head_branch===spec.branch&&run.head_branch===spec.branch,"Current workflow branch and identities");
 for(const n of[2,3,5,6,7])require(job.steps.some(x=>x.number===n&&x.status==="completed"&&x.conclusion==="success"),"Observed successful step"+n);
 require(job.steps.some(x=>x.number===4&&x.status==="completed"&&x.conclusion==="failure")&&job.steps.some(x=>x.number===8&&x.status==="completed"&&x.conclusion==="skipped"),"Host step failed; optional upload skipped");
 require(active.schema==="p196-a0-full34-post-audit-activation-v1"&&active.state==="ROOT_BOUND_ONE_AUDIT_PRIMARY_FOR_FULL34"&&active.base_commit===expected.base_commit,"Exact active source state/base");
 require(active.controller_git_blob===fixed.host&&active.spec_git_blob===fixed.spec&&active.workflow_git_blob===fixed.workflow&&active.selector_git_blob===pin(I.selector.record).computed_git_blob,"Actual activation exact producer identities");
 require(active.root_host_review===fixed.source_review&&active.fresh_carrier_clearance===fixed.clearance&&active.parent_artifact_id===17971991313,"Actual source review and closed362 parent");
 require(clearance.source_base===expected.base_commit&&clearance.owner===179&&clearance.parent.artifact.id===17971991313&&clearance.original_status_at_clearance.archive_requests===0,"Prior sole-parent reservation");
 bound(clearance.source_review,B.source_review.record,"Clearance exact review");
 for(const[k,source]of Object.entries({controller:B.host,spec:B.spec,selector:I.selector,workflow:B.workflow}))bound(sourceReview.selected[k],source.record,"Original Root-reviewed source "+k);
 require(spec.component.native_group_caps.wall_seconds===1200&&spec.component.native_group_caps.cpu_seconds===1200&&spec.component.native_prior_debits.wall_seconds===0&&spec.component.native_prior_debits.cpu_seconds===0,"Fixed unchanged native group/prior");
 eq(scope.native_group_caps,spec.component.native_group_caps,"Native scope group unchanged");eq(scope.native_prior_debits,spec.component.native_prior_debits,"Native scope prior unchanged");
 require(scope.targets.length===2&&scope.counts.explicit_arguments===34&&scope.counts.native_stages===6,"Planned full34 scope only, no inferred completion");
 bound(spec.component.controller,B.native_controller.record,"Unchanged ca84 native controller");
 require(workflow.includes('if: always()')&&workflow.indexOf("Upload complete primary custody")<workflow.indexOf("Select bounded companion")&&workflow.includes("continue-on-error: true"),"Independent primary custody and optional isolation");
 const M=authored(I.exact_markers,"Literal five marker extractions"),SO=authored(I.source_order,"Exact selected source-order evidence");
 bound(M.original_log,B.log.record,"Marker whole LOG identity");
 const names=["FULL34_AUDIT_SOURCE","FULL34_AUDIT_HOST_FAILURE","FULL34_HOST_BINDING_EXPORT","FULL34_AUDIT_CUSTODY","FULL34_AUDIT_COMPACT"];
 eq(Object.keys(M.markers).sort(),[...names].sort(),"Exact five distinct marker names");
 const contentLines=log.split(/\n/).map(x=>x.replace(/\r$/,"").replace(/^\uFEFF/,"").replace(/^\d{4}-\d{2}-\d{2}T\S+\s/,""));
 const values={};
 for(const name of names){
   const m=M.markers[name],matches=contentLines.map((s,i)=>({s,i})).filter(x=>x.s.startsWith(name+" "));
   require(matches.length===1,"One observed marker "+name);
   require(matches[0].i+1===m.line_number&&matches[0].s.slice(name.length+1)===m.original_payload,"Original marker line/payload "+name);
   require(log.slice(m.line_character_offset,m.line_character_offset+m.original_timestamped_line.length)===m.original_timestamped_line,"Complete timestamped line substring "+name);
   require(log.slice(m.payload_character_offset,m.payload_character_offset+m.original_payload.length)===m.original_payload,"Exact JSON byte substring "+name);
   require(U.utf8Encode(log.slice(0,m.line_character_offset),33554432).length===m.line_byte_offset&&U.utf8Encode(log.slice(0,m.payload_character_offset),33554432).length===m.payload_byte_offset,"Exact UTF8 LOG offsets "+name);
   bound(id(m.original_payload),m.payload_record,"Literal marker payload identity "+name);bound(id(m.original_timestamped_line),m.line_record,"Literal timestamped line identity "+name);
   const value=U.parseLosslessJSON(m.original_payload).value;eq(value,m.value,"Lossless marker JSON "+name);values[name]=value;
 }
 const src=values.FULL34_AUDIT_SOURCE,fail=values.FULL34_AUDIT_HOST_FAILURE,exp=values.FULL34_HOST_BINDING_EXPORT,cus=values.FULL34_AUDIT_CUSTODY,compact=values.FULL34_AUDIT_COMPACT;
 require(src.status==="EXACT_SOURCE_GATE_PASSED"&&src.source_commit===expected.source_commit&&src.selected_files===26&&src.new_modules===2&&src.full_endpoints===2&&src.explicit_arguments===34&&src.provider_requests===0,"Actual source26 preflight passed");
 require(fail.type==="FileNotFoundError"&&fail.message==="[Errno 2] No such file or directory: '/home/runner/work/p196-algorithm/p196-algorithm/research/checkpoints/serotine90-zero-gap-predecessor/a0-full34-post-remaining3-host'","Exact observed first stale-directory failure");
 const missing=["receipts/current-component-binding.json","receipts/materialized-component-binding.json"],report=exp.report;
 require(exp.schema==="p196-full34-host-original-component-bindings-export-v1"&&exp.receipt==="receipts/component-bindings-export.json","Exact original binding EXPORT marker schema");
 require(report.schema===exp.schema&&report.status==="PRESENT_ORIGINAL_BINDINGS_ONLY_NO_NATIVE_ACCEPTANCE"&&report.source_commit===expected.source_commit&&report.run_id===String(expected.run_id)&&report.attempt==="1","Exact diagnostic exporter identity");
 eq(report.files,{},"No present current binding originals");eq(report.missing_originals,missing,"Both binding originals explicitly absent");eq(report.export_errors,[],"No exporter errors hidden");
 eq(report.caps,spec.host_binding_export,"All exact finite binding export caps");
 for(const k of["native_processes","native_raw_members_added","original_bytes_rewritten","missing_originals_synthesized","provider_requests","raw_frame_console_bytes","raw_original_bytes_read"])require(report[k]===0,"Honest zero binding exporter "+k);
 require(report.native_acceptance_claimed===false,"Binding exporter claims no native acceptance");
 require(exp.record.bytes===1391&&pin(exp.record).computed_git_blob==="42f0827c57b91a47a8bdabbc6b078772706c31f9","Artifact-only export receipt identity retained");
 require(M.markers.FULL34_HOST_BINDING_EXPORT.payload_record.bytes===1476&&pin(M.markers.FULL34_HOST_BINDING_EXPORT.payload_record).computed_git_blob!==pin(exp.record).computed_git_blob,"Raw marker is not the unheld pretty receipt file");
 for(const name of["ORIGINAL18_NATIVE_RAW_BEGIN","ORIGINAL18_NATIVE_RAW_CHUNK","ORIGINAL18_NATIVE_RAW_COMPLETE","ORIGINAL18_NATIVE_RAW_MISSING"]){
   require(exporter.includes('print("'+name+' '),"Exact native producer prefix "+name);
   require(!contentLines.some(x=>x.startsWith(name+" ")),"No current native frame "+name);
 }
 for(const name of["FULL34_HOST_BINDING_BEGIN","FULL34_HOST_BINDING_CHUNK","FULL34_HOST_BINDING_COMPLETE","A0_FULL34_ATTEMPT"])require(!contentLines.some(x=>x.startsWith(name+" ")),"No current frame/attempt "+name);
 bound(SO.host,B.host.record,"Source order exact host");bound(SO.spec,B.spec.record,"Source order exact spec");bound(SO.native_controller,B.native_controller.record,"Source order exact unchanged native");
 for(const[n,f]of Object.entries(SO.fragments)){
   require(host.slice(f.character_offset,f.character_offset+f.body.length)===f.body,"Complete selected source fragment "+n);
   require(U.utf8Encode(host.slice(0,f.character_offset),33554432).length===f.byte_offset,"Source fragment exact byte offset "+n);
   bound(id(f.body),f.record,"Source fragment identity "+n);
 }
 const material=SO.fragments.materialize_parent27.body,binding=SO.fragments.actual_component_binding.body,execute=SO.fragments.execute_component.body,runSource=SO.fragments.run.body;
 const before=(s,a,b,label)=>{const x=s.indexOf(a),y=s.indexOf(b);require(x>=0&&y>x,label);};
 before(runSource,"self.authenticate_audit_primary(path)","self.execute_component()","Parent authentication precedes native-input preparation");
 before(binding,"parent_root = self.materialize_parent27()","binding.update(","Materialization before current authority update");
 before(binding,"binding.update(","self.component.check_binding(binding,self.scope)","Current binding validation after materialization");
 before(binding,"self.component.check_binding(binding,self.scope)",'new_bytes(path,raw,self.out,readonly=True)',"Current binding write last");
 before(execute,"self.actual_component_binding()","self.component.CompactInput(","Actual binding before CompactInput");
 before(execute,"self.component.CompactInput(","prepared.authenticate().materialize_runtime()","CompactInput before component runtime preparation");
 before(execute,"prepared.authenticate().materialize_runtime()",'"receipts/materialized-component-binding.json"',"Runtime preparation before materialized binding");
 before(execute,'"receipts/materialized-component-binding.json"',"self.component.AZeroFullConsumers(","Materialized binding before native gate construction");
 before(execute,"self.component.AZeroFullConsumers(","gate.run()","Gate construction precedes sole native run");
 require((host.match(/self\.component\.AZeroFullConsumers\(/g)||[]).length===1&&(host.match(/\bgate\.run\(\)/g)||[]).length===1&&(host.match(/\.materialize_runtime\(\)/g)||[]).length===1,"Single native entry and runtime preparation path");
 before(material,'("root_review_file","root_admission_record"','("peer_review_file","independent_review_record"',"Root review is first physical authority read");
 require(material.includes('file_record(self.workspace/safe_relative(inp[role]),')&&material.includes('known[record_key]["bytes"],True,tick=self.remaining)'),"Exact failing review-file lookup");
 before(material,'file_record(self.workspace/safe_relative(inp[role]),','self.accepted_input_record = new_json',"Missing authority precedes accepted349 materialization receipt");
 const olddir="research/checkpoints/serotine90-zero-gap-predecessor/a0-full34-post-remaining3-host",newdir="research/checkpoints/serotine90-zero-gap-predecessor/a0-full34-post-audit-host";
 for(const[role,file]of[["root_review_file","root"],["peer_review_file","peer"]]){
   require(spec.accepted_next18_input[role]===olddir+"/accepted349/"+file+".original.json","Exact stale runtime pointer "+role);
   require(!spec.source_files.some(x=>x.path===spec.accepted_next18_input[role]),"Stale pointer outside selected source rows "+role);
   const good=spec.source_files.find(x=>x.path===newdir+"/accepted349/"+file+".original.json");
   require(!!good,"Exact available current source row "+role);
   bound(good,spec.accepted_next18[file==="root"?"root_admission_record":"independent_review_record"],"Same genuine349 authority bytes "+role);
   require(workflow.includes("/"+newdir+"/")&&!workflow.includes("/"+olddir+"/"),"Sparse checkout selects new directory only "+role);
 }
 require(cus.status==="COMPLETE_OUTPUT_INVENTORY"&&cus.files===1871&&cus.unverified_files===0&&cus.custody_errors===0&&cus.whole_audit_verified===true&&cus.retained_compact320_verified===true&&cus.native_acceptance===false,"Observed complete1871 payload custody");
 eq(cus.fallback_upload_paths,[],"No fallback path omissions");eq(cus.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1},"Exactly one parent metadata/endpoint/storage path");
 require(pin(cus.binding_record).computed_git_blob==="5a480c9bbf5cb46e0a8eb85bc11ec7c8a6a20ada"&&cus.binding_record.bytes===745791&&cus.binding_record.sha256==="c31e87a03f642f81419ac9a643e62e7bba1e19b3e491310cdbfc79e6f60be915","Exact artifact-only current binding observation");
 require(host.includes('rec = new_json(binding_path,result,out)')&&host.includes('"files":len(files)')&&host.includes('"copied_files":len(files)')&&host.includes('require(member != spec["paths"]["binding"]'),"Inventory excludes its own final binding;1872 complete regular members");
 require(compact.status==="OMITTED_NO_PARTIAL_COMPANION_SELECTION"&&compact.primary_retained===true&&compact.native_acceptance_changed===false&&compact.provider_requests===0&&compact.native_processes===0,"Whole companion omitted without changing primary/native status");
 require(compact.failure.type==="RuntimeError"&&compact.failure.message==="Required original current member is absent: receipts/accepted349-input-materialization.json","Exact absent materialization reason");
 require(selector.includes("receipts/accepted349-input-materialization.json")&&selector.includes("Required original current member is absent:"),"Selector omission joins exact producer requirement");
 require(arts.total_count===1&&arts.artifacts.length===1,"One sole output artifact, no companion");
 const a=arts.artifacts[0];
 require(a.id===17972463584&&a.name==="a0-full34-post-audit-52101848951-1"&&a.size_in_bytes===7259174803&&a.digest==="sha256:2b5d3627f46e00ea2fde12d23f0e6026379c47013fecefb399ccee87bf3da4f9"&&!a.expired,"Exact new366 artifact");
 require(a.workflow_run.id===expected.run_id&&a.workflow_run.head_sha===expected.source_commit&&a.workflow_run.head_branch===spec.branch,"Artifact/current execution join");
 require(log.includes("Finished uploading artifact content to blob storage!")&&log.includes("SHA256 digest of uploaded artifact zip is "+a.digest.slice(7))&&log.includes("Final size is "+a.size_in_bytes+" bytes. Artifact ID is "+a.id),"Original complete upload size/hash/id");
 const intent=authored(I.log_intent,"Saved acquisition intent"),outcome=authored(I.log_outcome,"Saved acquisition outcome");
 require(pin(I.log_intent.record).computed_git_blob==="c604cc2e0a3958f3337ba643bd15090a8cb069f7"&&pin(I.log_outcome.record).computed_git_blob==="122e45f905bc6a1ca24c4ce190ca240ebdc224b6","Exact original LOG custody records");
 eq(intent.execution,B.execution,"Acquisition original execution");eq(outcome.execution,B.execution,"Closed LOG original execution");
 require(intent.original_log_requests_before===0&&intent.authorized_maximum_log_requests===1&&outcome.original_log_requests===1&&outcome.repeat_requests_authorized===false&&outcome.status==="EXACT_ORIGINAL_LOG_SAVED_REMOTE_CLOSED","One original LOG request closed");
 bound(outcome.original_log,B.log.record,"Saved whole original LOG");bound(outcome.intent,I.log_intent.record,"Exact prior acquisition intent");
 require(B.original_log_requests===1&&B.current_output_archive_requests===0&&outcome.archive_requests===0&&I.current_output_archive_requests===0,"No current output archive request");
 require(R.status==="VERIFIED_PRE_NATIVE_PATH_FAILURE_COMPLETE_CUSTODY_ZERO_PROOF_CREDIT"&&R.check_count===85&&R.checks.length===85,"Existing Root diagnostic85 retained, not rerun");
 for(const k of["native_stages","source_compiles","replays","full_audits","compiler_observations","native_wall_debit","native_cpu_debit"])require(R[k]===0,"Independently corroborated Root zero-native field "+k);
 require(R.native_acceptance===false&&R.payload_files===1871&&R.regular_files===1872&&R.new366_archive==="UNREQUESTED_ROOT179_ONLY"&&R.old362_archive==="CONSUMED_ONCE_CLOSED","Root custody-only boundary");
 eq(R.output_primary,a,"Exact Root artifact conclusion");bound(R.current_output_binding_record,cus.binding_record,"Exact Root binding observation");
 const join={source_marker:"FULL34_AUDIT_SOURCE",host_failure:"FULL34_AUDIT_HOST_FAILURE",binding_export_metadata:"FULL34_HOST_BINDING_EXPORT",custody_marker:"FULL34_AUDIT_CUSTODY",optional_companion:"FULL34_AUDIT_COMPACT"};
 for(const[k,name]of Object.entries(join)){require(R[k].body===M.markers[name].original_payload&&R[k].line_index+1===M.markers[name].line_number,"Root preserves exact marker "+name);bound(R[k].record,M.markers[name].payload_record,"Root marker identity "+name);}
 return{
  schema:"p196-original366-independent-pre-native-failure-review-v1",
  status:"PASS_INDEPENDENT_PRE_NATIVE_FAILURE_AND_REPORTED_COMPLETE_CUSTODY_NO_PROOF_CREDIT",
  execution:B.execution,root_diagnostic_input:I.root_provenance_input.record,root_diagnostic_result:I.root_diagnostic_result.record,
  original_log:B.log.record,terminal_jobs:B.jobs.record,terminal_run:B.run.record,artifacts_metadata:B.artifacts.record,
  selected_host:B.host.record,selected_spec:B.spec.record,selected_workflow:B.workflow.record,unchanged_native_controller:B.native_controller.record,
  exact_marker_envelopes:M.markers,source_order:SO,output_primary:a,
  producer_reported_payload_files:1871,producer_reported_regular_files:1872,reported_primary_binding:cus.binding_record,
  reported_binding_body:"ARTIFACT_ONLY_UNREQUESTED",reported_export_receipt:exp.record,reported_export_receipt_body:"ARTIFACT_ONLY_NOT_SYNTHESIZED",
  missing_current_bindings:missing,current_native_raw_frames:0,current_native_stages:0,source_compiles:0,same_object_replays:0,full_audits:0,compiler_observations:0,
  added_native_wall_debit:0,added_native_cpu_debit:0,native_debit_basis:"No Lean process reached; zero added native debit is a source-order conclusion, not a measurement of host Python/transfer CPU.",
  observed_failure_role:"root_review_file",second_stale_peer_lookup_reached:false,
  stale_paths:SO.stale_pointers,optional_companion:compact,request_counts:cus.request_counts,
  original_log_requests_by_Root:1,original_log_closed:true,old362_endpoint_closed:true,current366_endpoint:"UNREQUESTED_ROOT179_ONLY",
  future_custody_use:"Only the new366 primary identity may be bound by Root for a later single intake; fresh complete archive/inventory authentication is still required. This review does not request it or grant native acceptance.",
  binary_payloads_independently_acquired:false,complete_archive_inventory_body_held:false,archive_bytes_independently_inspected:false,
  new_mathematical_endpoints:0,native_acceptance:false,root_admission:false,
  full_success_checker_invocations:0,author_diagnostic_verifier_replays:0,native_decoder_invocations:0,binding_decoder_invocations:0,
  provider_requests_by_reviewer:0,archive_requests_by_reviewer:0,native_processes_by_reviewer:0,ref_changes_by_reviewer:0,
  authorship_disclosure:I.authorship_disclosure,checks,check_count:checks.length
 };
}
