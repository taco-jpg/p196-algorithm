/* Independent genuine372 pre-native failure/custody review.
 Pure source/data code. No provider, LOG/archive acquisition, native process, decoder or author-verifier invocation. */
function reviewFoundationFull93Actual372Failure(I,U){
 const checks=[];
 const req=(v,m)=>{if(!v)throw Error("Independent372: "+m);checks.push(m);};
 const obj=v=>v!==null&&typeof v==="object"&&!Array.isArray(v);
 const own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
 const same=(a,b,m)=>req(U.equalLosslessValues(a,b),m);
 const keys=(o,w,m)=>{req(obj(o),m+" object");same(Object.keys(o).sort(),[...w].sort(),m+" fields");};
 const pin=r=>{
  req(obj(r),"Complete byte identity");
  const n=["bytes","size"].filter(k=>own(r,k)).map(k=>r[k]),g=["computed_git_blob","git_blob"].filter(k=>own(r,k)).map(k=>r[k]);
  req(n.length>0&&n.every(x=>Number.isSafeInteger(x)&&x>=0&&x===n[0]),"Consistent exact byte length");
  req(g.length>0&&g.every(x=>/^[0-9a-f]{40}$/.test(x)&&x===g[0])&&/^[0-9a-f]{64}$/.test(r.sha256),"Consistent Git/SHA");
  return{bytes:n[0],computed_git_blob:g[0],sha256:r.sha256};
 };
 const id=t=>U.rawIdentity(U.utf8Encode(t,33554432));
 const bound=(a,b,m)=>{U.assertIdentity(pin(a),pin(b),m);checks.push(m);};
 const text=(p,m)=>{req(obj(p)&&typeof p.body==="string",m+" complete raw body");bound(id(p.body),p.record,m+" full identity");return p.body;};
 const original=(p,m)=>U.parseLosslessJSON(text(p,m)).value;
 const authored=(p,m)=>JSON.parse(text(p,m));
 const E={source_commit:"b35862168665d7e9561091675b697b2263745e48",base_commit:"100387d18bb58e44e54b564c4143c8ecc6b0960a",run_id:52114242993,job_id:161144045714,attempt:1,terminal_outcome:"FAILURE"};
 req(I&&I.schema==="p196-foundation-full93-actual372-independent-diagnostic-input-v1"&&I.status==="GENUINE_SAVED_PRE_NATIVE_FAILURE_ORIGINALS","Dedicated genuine failure input");
 same(I.execution,E,"Exact current372 execution");
 text(I.utility,"Literal raw byte utility");req(pin(I.utility.record).computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa","Exact lossless utility");
 const input=authored(I.root_input,"Whole saved Root original-input wrapper");
 req(pin(I.root_input.record).computed_git_blob==="2d9ff8eaa517bf965d1f26c500a51c65b0a2df7d","Exact complete original provenance input");
 const rootReview=authored(I.root_review,"Root diagnostic result as data only");
 req(pin(I.root_review.record).computed_git_blob==="4071f7a4c37f8f317c58d4628f61654dce0f4cd2","Exact existing Root63 result; no rerun");
 keys(I.operations,["provider_requests","original_log_requests","archive_requests","native_runs","ref_changes","author_success_verifier_invocations","author_failure_verifier_replays","native_decoder_invocations","binding_decoder_invocations","synthetic_native_receipts","old_source_or_proof_suite_reruns"],"Forbidden operations");
 req(Object.values(I.operations).every(x=>x===0),"No acquisition/native/author-suite repetition");
 const R=input.records;
 keys(R,["host","spec","producer369","activation","inactive","source_review","clearance","terminal_run","terminal_jobs","terminal_artifacts","original_log","intent","closure"],"Whole genuine Root record inventory");
 for(const[k,v]of Object.entries(R))text(v,"Genuine "+k);
 const sources={host:R.host,spec:R.spec,parent369_producer:R.producer369,inactive:R.inactive,...I.additional_sources};
 const selected={host:"a56c7be2cb6f6f200f6a31e99390e99ca9fa3c0b",spec:"8e25d5a4f9c4ef74991996335810eb7d13d9ac1e",parent369_producer:"0df9eed1c7f2bbc55cb9832428393ec73e3f04b5",inactive:"58528e2b1a008740e442e599dafa96270b03a23f",workflow:"0dc33a47d25198c36f0c14f1c2f7afcf935e3d8b",selector:"4a9d240993ef0f8cf74e3f0fd02e961a1784b509",native_controller:"a02502cb75274abeedab9f8bde82592fed8675a0",native_scope:"7e1852c933a6c9db6e76d712cbcadd9e88443432",native_engine:"c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a",native_exporter:"690777b2d99c3ea6284581dbe5f4f1c423d58e91"};
 keys(sources,Object.keys(selected),"Selected source closure");
 for(const[k,g]of Object.entries(selected)){text(sources[k],"Source "+k);req(pin(sources[k].record).computed_git_blob===g,"Exact selected "+k);}
 const spec=JSON.parse(sources.spec.body),scope=JSON.parse(sources.native_scope.body),inactive=JSON.parse(sources.inactive.body);
 req(spec.parent.source_commit==="e2a2bbb381ba150ca64b441eefa8aed5cd1a9325"&&spec.parent.run_id===52107789627&&spec.parent.job_id===161123498714&&spec.parent.artifact.id===17975892589,"Exact consumed369 custody parent");
 req(spec.parent.artifact.bytes===9076245204&&spec.parent.artifact.sha256==="d31ad7c7a7d6f63e58642d2afe46d3e11c5a6c138b906a83cb57dbe6d3cb326c","Exact original369 whole archive descriptor");
 same(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Unchanged1200 cumulative native group");
 same(scope.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0},"Prelaunch zero prior full93 cost");
 req(scope.counts.fresh_modules===2&&scope.counts.new_full_endpoints===3&&scope.counts.explicit_arguments===93&&scope.counts.native_stages===6,"Declared future2/3/93/6 scope");
 same(scope.targets.map(r=>r.full_statements.map(s=>s.explicit_arguments)),[[24],[25,44]],"Complete declared full24/full25/full44 callers");
 same(spec.component.native_counts,scope.counts,"Host/native declared scope equality");
 req(scope.counts.retained_parent_objects===25&&scope.counts.retained_parent_context_files===60&&scope.counts.initial_context_files===64&&scope.counts.final_context_objects===27&&scope.counts.final_context_files===66,"Declared25/60 to27/66 is not observed native execution");
 req(spec.limits.parent_max_archive_bytes===18253611008&&spec.limits.collection_total_bytes===23622320128,"Explicit17GiB intake and22GiB collection caps");
 const jobs=original(R.terminal_jobs,"Whole terminal jobs"),run=original(R.terminal_run,"Whole terminal run"),artifacts=original(R.terminal_artifacts,"Whole artifact metadata");
 req(jobs.total_count===1&&Array.isArray(jobs.jobs)&&jobs.jobs.length===1,"Exactly one original terminal job");
 const job=jobs.jobs[0];
 req(job.id===E.job_id&&job.run_id===E.run_id&&job.run_attempt===1&&job.head_sha===E.source_commit&&job.head_branch===spec.branch,"Current original job execution");
 req(job.status==="completed"&&job.conclusion==="failure"&&job.workflow_name===spec.workflow.name&&job.name===spec.workflow.job_name,"Exact terminal failed workflow");
 req(run.id===E.run_id&&run.head_sha===E.source_commit&&run.run_attempt===1&&run.head_branch===spec.branch&&run.status==="completed"&&run.conclusion==="failure"&&run.name===spec.workflow.name,"Whole original run execution/outcome");
 const step=n=>{const rows=job.steps.filter(x=>x.number===n);req(rows.length===1&&rows[0].status==="completed","Unique completed original step "+n);return rows[0];};
 for(const n of[2,3,5,6])req(step(n).conclusion==="success","Observed source/custody success step "+n);
 req(step(4).conclusion==="failure","Original host-execution step failed");
 req(step(7).name==="Select exact runtime companion after complete primary custody"&&step(7).conclusion==="success"&&step(8).name==="Upload complete runtime-only companion"&&step(8).conclusion==="skipped","Optional selection completed with upload skipped");
 const activation=original(R.activation,"Actual original activation");
 authored(R.source_review,"Complete prelaunch Root source review");authored(R.clearance,"Complete current intake clearance");
 same(activation,{...inactive,state:"ROOT_BOUND_ONE_SUCCESSFUL_FULL34_RECOVERY_PRIMARY_FOR_FOUNDATION_FULL93",base_commit:E.base_commit,root_host_review:pin(R.source_review.record).computed_git_blob,fresh_carrier_clearance:pin(R.clearance.record).computed_git_blob},"Exact current activation");
 req(activation.controller_git_blob===selected.host&&activation.spec_git_blob===selected.spec&&activation.workflow_git_blob===selected.workflow&&activation.parent_artifact_id===spec.parent.artifact.id,"Actual selected host and sole parent");
 req(input.activation_delta.length===2&&input.activation_delta.some(x=>x.path===spec.workflow.active_path&&x.before===null&&x.after.sha===selected.workflow)&&input.activation_delta.some(x=>x.path===spec.workflow.activation_path&&x.before.sha===selected.inactive&&x.after.sha===pin(R.activation.record).computed_git_blob),"Exactly two authorized activation paths");
 req(sources.workflow.body.includes('= "'+selected.host+'"')&&sources.workflow.body.includes('= "'+selected.spec+'"'),"Workflow authenticates the exact source before intake");
 const closure=authored(R.closure,"Original LOG acquisition closure");authored(R.intent,"Original LOG acquisition intent");
 req(pin(R.original_log.record).computed_git_blob==="76e21951fa1eaaa9ad9dea0140be430653ecba18"&&pin(R.original_log.record).bytes===88877&&pin(R.original_log.record).sha256==="9c097024a739b4925d718036254c65d24d3dfefe7c93fabbcf9227abb741917b","Complete original372 LOG exact identity");
 req(pin(R.closure.record).computed_git_blob==="9749cea1fc5d97e8d613cefdb45e90a6310ee42a"&&closure.status==="COMPLETE_ONE_CALL_SAVED_EXACT_CLOSED","One genuine completed LOG acquisition");
 for(const k of["source_commit","base_commit","run_id","job_id","attempt"]){same(closure[k],E[k],"Closure current "+k);same(input.execution[k],E[k],"Input current "+k);}
 req(closure.terminal_conclusion==="failure"&&closure.provider_calls===1&&closure.second_call_authorized===false&&closure.output_archive_calls===0&&closure.new_primary_body_held===false,"Closed LOG and untouched new primary");
 bound(closure.original_log,R.original_log.record,"Exact closed LOG pin");bound(closure.intent,R.intent.record,"Exact pre-acquisition intent");
 req(input.original_log_provider_requests===1&&input.current_output_archive_requests===0&&input.current_output_archive_body_held===false,"Input preserves actual original request boundary");
 const lines=R.original_log.body.split(/\r?\n/).map((line,index)=>({line:index+1,raw:line,clean:line.replace(/^\uFEFF/,"").replace(/^\d{4}-\d{2}-\d{2}T\S+\s/,"")}));
 const marker=name=>{
  const prefix=name+" ",hits=lines.filter(x=>x.clean.startsWith(prefix));req(hits.length===1,"One exact original "+name);
  const hit=hits[0],raw=hit.clean.slice(prefix.length);return{line:hit.line,raw,record:id(raw),value:U.parseLosslessJSON(raw).value};
 };
 const source=marker("FOUNDATION93_CURRENT_FULL34_RECOVERY_SOURCE"),failure=marker("FOUNDATION93_CURRENT_FULL34_RECOVERY_HOST_FAILURE"),
  bindingExport=marker("FOUNDATION93_HOST_BINDING_EXPORT"),custody=marker("FOUNDATION93_CURRENT_FULL34_RECOVERY_CUSTODY"),optional=marker("FOUNDATION93_RUNTIME_COMPACT");
 req(source.line<failure.line&&failure.line<bindingExport.line&&bindingExport.line<custody.line&&custody.line<optional.line,"Observed source/failure/export/custody/optional order");
 same(source.value,{explicit_arguments:93,full_audits:2,object_replays:2,provider_requests:0,selected_files:17,source_commit:E.source_commit,source_compiles:2,status:"EXACT_SOURCE_GATE_PASSED"},"Source gate reports intended scope, not successful native execution");
 same(failure.value,{message:"'current_primary_artifact'",type:"KeyError"},"Exact original failure text");
 same(closure.observed_failure,failure.value,"Closure preserves the observed exception");
 const nativeFrames=lines.filter(x=>/^ORIGINAL18_NATIVE_RAW_(BEGIN|CHUNK|COMPLETE|MISSING) /.test(x.clean));
 const bindingFrames=lines.filter(x=>/^FOUNDATION93_HOST_BINDING_(BEGIN|CHUNK|COMPLETE) /.test(x.clean));
 req(nativeFrames.length===0&&bindingFrames.length===0,"No original current native or binding transfer frames");
 const bx=bindingExport.value,br=bx.report,names=["receipts/current-component-binding.json","receipts/materialized-component-binding.json"];
 req(bx.schema===spec.host_binding_export.schema&&bx.receipt===spec.host_binding_export.receipt&&br.schema===bx.schema,"Separate original-binding exporter schema");
 bound(bx.record,{bytes:1461,computed_git_blob:"e49475ada9d3de9fd22ff50c8183ed74994e6f6b",sha256:"856c9aaa9540f5b51171093ee024989c1c76f1d3c9dc3e5d932abe441df0a5c1"},"Reported artifact-only binding-export receipt");
 req(br.status==="PRESENT_ORIGINAL_BINDINGS_ONLY_NO_NATIVE_ACCEPTANCE"&&br.source_commit===E.source_commit&&br.run_id===String(E.run_id)&&br.attempt===String(E.attempt),"Original export report binds current failure");
 same(br.caps,spec.host_binding_export,"Unchanged finite exporter limits");
 same(br.files,{},"No current original component binding supplied");
 same(br.missing_originals,names,"Both originals explicitly missing");
 same(br.export_errors,[],"No secondary export error");
 for(const k of["native_raw_members_added","native_processes","provider_requests","raw_frame_console_bytes","raw_original_bytes_read","original_bytes_rewritten","missing_originals_synthesized"])req(br[k]===0,"Exporter zero operation "+k);
 req(br.native_acceptance_claimed===false,"Export report does not claim proof acceptance");
 const c=custody.value;
 req(c.status==="COMPLETE_OUTPUT_INVENTORY"&&c.files===68&&c.unverified_files===0&&c.custody_errors===0&&c.fallback_upload_paths.length===0,"Reported complete68-payload output inventory");
 req(c.whole_current_full34_verified===true&&c.retained_compact320_verified===false&&c.native_acceptance===false,"Whole369 retained; compact not authenticated; no native credit");
 same(c.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1},"Exactly one actual parent intake");
 bound(c.binding_record,{bytes:23199,computed_git_blob:"c1d31b976c025c551f11863f88207c134dcd5c08",sha256:"1926e25aae1731bf3f4466cccef9544c551635d178445aa56d9c9e4bf47f9f8a"},"Exact reported current output binding");
 for(const k of["status","files","whole_current_full34_verified","retained_compact320_verified","request_counts"])same(closure.observed_collection[k],c[k],"Closure same custody fact "+k);
 bound(closure.observed_collection.binding_record,c.binding_record,"Closure same output-binding identity");
 const o=optional.value;
 same(o.failure,{message:"Exact immutable compact320 required",type:"RuntimeError"},"Exact original optional omission reason");
 req(o.status==="OMITTED_NO_RUNTIME_COMPANION"&&o.native_acceptance_changed===false&&o.native_processes===0&&o.provider_requests===0&&o.primary_retained===true&&o.partial_owned_directory_may_remain_unuploaded===true,"Optional failure retains primary and has no native effect");
 req(closure.optional_companion===o.status,"Closure preserves absent runtime companion");
 req(Array.isArray(artifacts.artifacts)&&artifacts.total_count===1&&artifacts.artifacts.length===1,"Only one observed output primary");
 const output=artifacts.artifacts[0],outputName="foundation-full93-post-full34-recovery-"+E.run_id+"-"+E.attempt;
 req(output.id===17977269883&&output.name===outputName&&output.size_in_bytes===9081714150&&output.digest==="sha256:db7fbb27d30a713b98962b36ed841d8a77a8f6d08f57462d01fcbd45b8ed7012"&&output.expired===false,"Exact current372 primary metadata");
 req(output.workflow_run.id===E.run_id&&output.workflow_run.head_sha===E.source_commit,"Original artifact source/run join");
 req(R.original_log.body.includes("Final size is "+output.size_in_bytes+" bytes. Artifact ID is "+output.id)&&R.original_log.body.includes(output.digest.slice(7)),"Genuine original LOG upload size/id/hash join");
 same(closure.new_primary,output,"Whole closure and terminal metadata primary agree");
 req(output.size_in_bytes<spec.limits.collection_total_bytes&&spec.parent.artifact.bytes<spec.limits.parent_max_archive_bytes,"Actual custody remains within explicit source limits");
 function method(body,name){
  const ls=body.split("\n"),start=ls.findIndex(s=>s.startsWith("    def "+name+"("));req(start>=0,"Whole source method "+name);
  let end=start+1;while(end<ls.length&&!(ls[end].trim()&&!ls[end].startsWith("        ")&&!ls[end].startsWith("    #")&&!ls[end].startsWith("    @")))end++;
  const raw=ls.slice(start,end).join("\n");return{first_line:start+1,last_line:end,raw,record:id(raw)};
 }
 function ordered(body,spans,label){let at=-1;for(const s of spans){const i=body.indexOf(s,at+1);req(i>at,label+" "+s);at=i;}}
 const host=sources.host.body,runMethod=method(host,"run"),auth=method(host,"authenticate_parent"),execute=method(host,"execute_component"),binding=method(host,"component_binding"),older=method(host,"authenticate_retained_failed366");
 ordered(runMethod.raw,["self.current_job(token)","path=self.acquire(token)","self.authenticate_parent(path)","self.execute_component()"],"Actual outer call order");
 req(runMethod.raw.includes("self.authenticate_parent(path)\n        self.execute_component()"),"Parent authentication must return before component execution");
 ordered(execute.raw,["self.component_binding()","self.component.CompactInput(self.scope,binding)","prepared.authenticate().materialize_runtime()",'self.out/"receipts/materialized-component-binding.json"',"self.component.FoundationFull93(","self.component_started=True","gate.run()"],"Actual component milestones");
 req(binding.raw.includes('self.out/"receipts/current-component-binding.json"')&&binding.raw.includes("new_bytes(path,raw,self.out,readonly=True)"),"First current binding written only inside component binding");
 req(!execute.raw.includes("current_primary_artifact")&&!sources.native_controller.body.includes("current_primary_artifact"),"Observed key is not read by native execution code");
 req(!host.replace(auth.raw,"").replace(older.raw,"").includes('["current_primary_artifact"]'),"All observed-key read sites lie inside parent authentication");
 req(auth.raw.includes('audit_validation,_=original("receipts/post-audit-primary-authentication.json")'),"Current reader consumes the actual carried369 retained-audit receipt");
 const wrong=[
  'audit_validation["current_primary_artifact"] == audit["artifact"]',
  'expected_record(audit_validation["primary_binding_record"],audit["binding_record"],"historical audit362 binding")',
  'expected_record(audit_validation["whole_current_primary_record"],self.audit_record,"retained audit validation bytes")'
 ];
 for(const s of wrong)req(auth.raw.includes(s),"Frozen incorrect retained-audit lookup "+s);
 ordered(auth.raw,wrong,"Exact three stale reader positions");
 const producer=sources.parent369_producer.body;
 const start=producer.indexOf('        receipt = {"schema":"p196-full34-post-audit-primary-authentication-v1",');
 const end=producer.indexOf('        new_json(self.out/"receipts/post-audit-primary-authentication.json",receipt,self.out)',start);
 req(start>=0&&end>start,"Full selected369 receipt constructor");
 const receipt=producer.slice(start,end);
 const correct=["retained_audit_artifact","retained_audit_binding_record","whole_retained_audit_record"];
 for(const k of correct)req(receipt.includes('"'+k+'":'),"Actual emitted retained-receipt field "+k);
 for(const k of["current_primary_artifact","primary_binding_record","whole_current_primary_record"])req(!receipt.includes('"'+k+'":'),"Stale read name absent from selected receipt "+k);
 req(auth.raw.includes('validation["current_primary_artifact"] == failed["artifact"]'),"Separate current366 receipt read has not been conflated");
 req(older.raw.includes('validation["current_primary_artifact"] == audit["artifact"]')&&older.raw.includes('validation["whole_current_primary_record"]')&&older.raw.includes('validation["primary_binding_record"]'),"Older failed366 reader remains separate; no proposed repair applied by reviewer");
 req(sources.native_exporter.body.includes('print("ORIGINAL18_NATIVE_RAW_BEGIN "')&&sources.native_exporter.body.includes('print("ORIGINAL18_NATIVE_RAW_COMPLETE "'),"Absence check uses literal native exporter prefixes");
 req(host.includes('host.run()\n    except BaseException as error:\n        failure=failure_record(error)')&&host.includes('print("FOUNDATION93_CURRENT_FULL34_RECOVERY_HOST_FAILURE "+json.dumps(failure,sort_keys=True),flush=True)'),"Reported KeyError is the actual outer run exception");
 req(host.includes('require(not errors and not unverified,"Partial current custody; all available originals remain uploaded")'),"Collector can separately succeed only with complete inventory");
 req(rootReview.status==="VERIFIED_PRE_NATIVE_FAILURE_NO_MATHEMATICAL_ADMISSION","Existing Root diagnosis is failure-only");
 for(const k of["source_commit","base_commit","run_id","job_id","attempt"])same(rootReview.execution[k],E[k],"Root diagnostic original "+k);
 same(rootReview.observed_failure,failure.value,"Independent exception agrees with saved Root result");
 for(const k of["native_processes","native_wall_debit","native_cpu_debit","new_mathematical_credit"])req(rootReview[k]===0,"No conflicting Root proof/native credit "+k);
 req(rootReview.original_native_attempt===null&&rootReview.original_native_acceptance===null&&rootReview.original_host_result_body_held===false,"Missing artifact-only evidence stays unheld");
 bound(rootReview.new_primary_binding,c.binding_record,"Root/independent exact output binding");
 same(rootReview.parent_provider_counts,c.request_counts,"Root/independent actual intake counts");
 bound(input.expected_binding,c.binding_record,"Complete input expected current binding");
 const orderEvidence={run:runMethod,authenticate_parent:auth,execute_component:execute,component_binding:binding,selected369_receipt_constructor:{raw:receipt,record:id(receipt)}};
 return{
  schema:"p196-foundation-full93-actual372-independent-failure-custody-review-v1",
  status:"PASS_INDEPENDENT_ACTUAL372_PRE_NATIVE_FAILURE_REPORTED_COMPLETE_CUSTODY_NO_PROOF_CREDIT",
  execution:E,root_original_input:pin(I.root_input.record),root_diagnostic:pin(I.root_review.record),
  originals:Object.fromEntries(Object.entries(R).map(([k,v])=>[k,pin(v.record)])),
  source_records:Object.fromEntries(Object.entries(sources).map(([k,v])=>[k,pin(v.record)])),
  original_markers:{source,failure,binding_export:bindingExport,custody,optional},
  current_protocol:{native_frames:0,binding_frames:0,present_binding_originals:0},
  declared_native_scope_only:scope.counts,
  conclusion:{native_started:false,source_compiles:0,same_object_replays:0,full_audits:0,compiler_observations:0,new_mathematical_endpoints:0,native_acceptance:false,added_native_wall_debit:0,added_native_cpu_debit:0,cost_basis:"NO_NATIVE_PROCESS_STARTED; NOT A MEASURED_PROCESS_COUNTER",full_batch_acceptance:false},
  source_order_evidence:orderEvidence,
  diagnosis:{observed_exception:failure.value,stale_reads:wrong,actual_constructor_fields:correct,location_qualification:"The LOG records KeyError only. Authentication-before-execution is a deduction from exact executed source and missing binding/frame evidence; no unexported Python failure-site traceback is invented."},
  custody:{status:c.status,payload_files:c.files,regular_files_including_binding:c.files+1,whole369_verified:c.whole_current_full34_verified,local_compact320_verified:c.retained_compact320_verified,binding_record:pin(c.binding_record),binding_body:"ARTIFACT_ONLY_UNACQUIRED",request_counts:c.request_counts,output_primary:output,output_archive_body:"UNREQUESTED_ROOT179_ONLY",runtime_companion:null,archive_member_bijection_independently_verified:false},
  binding_export:{raw_marker_record:bindingExport.record,artifact_receipt_record:pin(bx.record),artifact_receipt_body:"ARTIFACT_ONLY_UNACQUIRED",receipt_reconstructed:false,report:br},
  source_success_template:{paused:true,current_success_verifier_invocations:0,originals_filled_into_success_template:false},
  no_success_native_verifier_applied:true,no_success_host_verifier_applied:true,no_log_protocol_decoder_invoked:true,
  new_original_acquisitions:0,new_archive_acquisitions:0,native_runs:0,ref_changes:0,
  next_custody_boundary:"Only the new372 primary may be reserved by Root for a later reviewed recovery. The consumed369 endpoint is closed. This diagnostic makes no artifact request and authorizes no retry of that endpoint.",
  mathematical_qualification:"No full93 endpoint was compiled, replayed or audited in actual372. All mathematical sources and accepted dependencies retain their prior statuses. This result supplies failure/custody evidence only.",
  authorship_disclosure:I.authorship_disclosure,checks,check_count:checks.length
 };
}
