/* Source-only check. No Python, native verifier, archive, network, or execution fixture is invoked. */
function verifyFoundation93PostFull34HostSource(input,U) {
  "use strict";
  const checks=[];
  function ok(name,value,detail){if(!value)throw new Error("SOURCE_CHECK_FAILED: "+name);checks.push({name,status:"PASS",...(detail===undefined?{}:{detail})});}
  function canon(v){if(Array.isArray(v))return v.map(canon);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])]));return v;}
  const same=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
  const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
  const hash=b=>U.rawIdentity(U.utf8Encode(b,U.LIMITS.logical_record_bytes));
  function body(ref){ok("complete pool body "+ref,typeof input.pool[ref]?.body==="string");return input.pool[ref].body;}
  function item(path){const rows=input.selected.filter(x=>x.path===path);ok("unique selected "+path,rows.length===1);return rows[0];}
  function method(source,start,end){const a=source.indexOf(start),b=source.indexOf(end,a+start.length);ok("bounded source block "+start,a>=0&&b>a);return source.slice(a,b);}
  function contains(label,source,parts){for(const [n,part] of parts.entries())ok(label+" ["+n+"]",source.includes(part),part);}
  function lexical(source){
    const stack=[],pairs={")":"(","]":"[","}":"{"};let i=0,state="code",quote="",triple=false;
    while(i<source.length){
      const c=source[i];
      if(state==="comment"){if(c==="\n")state="code";i++;continue;}
      if(state==="string"){
        if(c==="\\"){i+=2;continue;}
        if(triple&&source.slice(i,i+3)===quote.repeat(3)){i+=3;state="code";continue;}
        if(!triple&&c===quote){i++;state="code";continue;}
        i++;continue;
      }
      if(c==="#"){state="comment";i++;continue;}
      if(c==="'"||c==='"'){quote=c;triple=source.slice(i,i+3)===c.repeat(3);state="string";i+=triple?3:1;continue;}
      if("([{".includes(c))stack.push(c);
      else if(")]}".includes(c)){if(stack.pop()!==pairs[c])return false;}
      i++;
    }
    return (state==="code"||state==="comment")&&stack.length===0;
  }
  ok("source input only",input.schema==="p196-foundation-full93-post-full34-source-input-v1"&&input.future_actual_input===null);
  ok("all operation counts zero",Object.values(input.actions).every(x=>x===0));
  ok("producer authorship disclosed",input.source_authorship.current_agent==="/root/current_gaps"&&input.source_authorship.producer_authored_by==="/root/zero_gap_review"&&input.source_authorship.independent_current_host_review===null);
  ok("exact byte utility",pin(input.byte_utility.record).computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa"&&same(hash(input.byte_utility.body),pin(input.byte_utility.record)));
  for(const [ref,row] of Object.entries(input.pool)){
    ok("pool bytes "+ref,row.encoding==="utf-8"&&same(hash(row.body),pin(row.record))&&hash(row.body).computed_git_blob===ref);
  }
  ok("15 complete runtime bodies",input.selected.length===15&&new Set(input.selected.map(x=>x.path)).size===15);
  for(const row of input.selected){
    ok("selected identity "+row.path,same(pin(row.record),hash(body(row.body_ref))));
    ok("safe selected path "+row.path,!row.path.startsWith("/")&&!row.path.split("/").some(x=>!x||x==="."||x==="..")&&!row.path.includes("\\"));
  }
  const dir=input.directory;
  ok("exact packet directory",dir==="research/checkpoints/serotine90-zero-gap-predecessor/foundation-full93-post-full34-host");
  const hr=item(dir+"/foundation_full93_host.py"),sr=item(dir+"/host-spec.json"),wr=item(dir+"/workflow.inactive.yml"),ar=item(dir+"/run-activation.json");
  const host=body(hr.body_ref),spec=JSON.parse(body(sr.body_ref)),workflow=body(wr.body_ref),activation=JSON.parse(body(ar.body_ref));
  ok("selected host",hr.body_ref==="6e44077bfc3622b1bdfd46017a1d3cd05f373a4b");
  ok("selected spec",sr.body_ref==="9b42ea3c189a9c7a3ed6bea6fcec3e9fdd41357e");
  ok("selected workflow",wr.body_ref==="f5202e96eea0910319731b02fd22a0aea91a497e");
  ok("selected inactive activation",ar.body_ref==="3404833c98ff3dc130a6d3cd50c21f194b55bf40");
  ok("whole inverse15/38/38",same(input.inverse.counts,{pairs:15,stages:38,positions:38,literal_copies:11}));
  for(const pair of input.inverse.pairs){
    let current=body(pair.before_ref);ok("inverse before "+pair.path,same(hash(current),pin(pair.before_record)));
    for(const [i,step]of pair.stages.entries()){
      ok("forward exact span "+pair.path+" "+i,current.slice(step.position,step.position+step.before.length)===step.before);
      current=current.slice(0,step.position)+step.after+current.slice(step.position+step.before.length);
    }
    ok("forward complete body "+pair.path,current===body(pair.after_ref)&&same(hash(current),pin(pair.after_record)));
    for(const [i,step]of [...pair.stages].reverse().entries()){
      ok("reverse exact span "+pair.path+" "+i,current.slice(step.position,step.position+step.after.length)===step.after);
      current=current.slice(0,step.position)+step.before+current.slice(step.position+step.after.length);
    }
    ok("reverse complete body "+pair.path,current===body(pair.before_ref));
    ok("inverse final selection "+pair.path,input.selected.some(r=>r.path===pair.path&&r.body_ref===pair.after_ref));
  }
  const bp=input.inverse.pairs.find(x=>x.path===hr.path),oldhost=body(bp.before_ref);
  const oldspec=JSON.parse(body(input.inverse.pairs.find(x=>x.path===sr.path).before_ref));
  ok("direct template preserved",bp.before_ref==="5bdcab1ed119bc31cd4afb1fa7450598dc099184"&&input.inverse.history.direct_audit_index.computed_git_blob==="c88278b19c7a9c0c8ceaf0065d8f220d92816474");
  ok("literal native/component restoration",same(spec.component,oldspec.component)&&same(spec.runtime,oldspec.runtime)&&same(spec.native_limits,oldspec.native_limits)&&same(spec.compact_preparation_limits,oldspec.compact_preparation_limits));
  ok("native component pins",spec.component.controller.computed_git_blob==="a02502cb75274abeedab9f8bde82592fed8675a0"&&spec.component.scope.computed_git_blob==="7e1852c933a6c9db6e76d712cbcadd9e88443432"&&spec.component.inactive_binding.computed_git_blob==="b7835502248a22725001c504a094659da27df04d");
  ok("literal compact descriptor",same(spec.nested356,oldspec.nested356));
  ok("full93 2/3/93/6 and25/60->25/64->27/66",same(spec.counts,{fresh_modules:2,full_endpoints:3,explicit_arguments:93,native_stages:6,retained_parent_objects:25,retained_parent_context_files:60,initial_context_files:64,final_context_objects:27,final_context_files:66,accepted_native_reruns:0,new_parent_objects_installed:0,whole_current_archives_retained:1,whole356_archive_copies:0,older352_349_extractions:0,historical_archive_endpoint_requests:0,local_compact_zip_extractions:1,whole_audit_archive_copies:0}));
  ok("native resources unchanged1200/0/8GiB/oneCPU",same(spec.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&same(spec.native_prior_debits,{attempts:0,wall_seconds:0,cpu_seconds:0})&&spec.native_limits.virtual_memory_bytes===8589934592&&spec.native_limits.one_cpu===true&&spec.native_limits.threads===1&&spec.native_limits.overall_wall_seconds===1800&&spec.native_limits.overall_cpu_seconds===1800);
  const nativeScope=JSON.parse(body(spec.component.scope.computed_git_blob));
  ok("exact target order and full arities",same(nativeScope.targets.map(x=>x.module),["P196.Direct196Nongrowth.FourNongrowingThirdSeventhObstruction","P196.Direct196Nongrowth.OlderThirdSecondProfileSeventhExclusion"])&&same(nativeScope.targets.map(x=>x.audit_example_arities),[[24],[25,44]])&&nativeScope.targets.every(x=>same(x.imports,["P196.Foundations.LychrelDigitSums"])));
  ok("future parent identity null",["source_commit","base_commit","run_id","job_id","attempt","binding_record","regular_files","payload_files","root_custody_review_record","independent_custody_review_record","native_admission_record","outcome","native_attempt_record","native_acceptance_record"].every(k=>spec.parent[k]===null)&&Object.values(spec.parent.artifact).every(x=>x===null));
  ok("future current execution null",Object.values(spec.future).every(x=>x===null));
  ok("inactive activation null",activation.state==="INACTIVE_SOURCE_ONLY"&&["parent_artifact_id","base_commit","root_host_review","fresh_carrier_clearance"].every(k=>activation[k]===null));
  ok("activation identity joins",activation.controller_git_blob===hr.body_ref&&activation.spec_git_blob===sr.body_ref&&activation.workflow_git_blob===wr.body_ref&&activation.workflow_path===spec.workflow.active_path&&activation.workflow_name===spec.workflow.name);
  contains("pre-provider fail-closed gate",host,['require(spec["state"] == "ROOT_BOUND_ONE_FULL34_PRIMARY_FOR_FOUNDATION_FULL93"','require_bound(spec)\n    workspace,tmp=','require_bound(self.spec)\n        token=','type(p["regular_files"]) is int','complete_record(p[key],key)','old_ids={spec["retained_audit"]["artifact"]["id"]']);
  ok("single current acquisition site",(host.match(/path=self\.acquire\(token\)/g)||[]).length===1&&(host.match(/self\.current_job\(token\)/g)||[]).length===1&&(host.match(/gate\.run\(\)/g)||[]).length===1);
  contains("exact current artifact and historical-denial route",host,['"a0-full34-post-audit-"+str(p["run_id"])+"-1"','require(p["artifact"]["id"] not in old_ids','p["native_admission_record"] is None']);
  ok("custody expansion bounds explicit",spec.limits.parent_max_archive_bytes===18253611008&&spec.limits.parent_expanded_bytes===18253611008&&spec.limits.audit_expanded_bytes===12884901888&&spec.limits.collection_total_bytes===23622320128&&spec.limits.compact_zip_bytes===1610612736);
  ok("bound audit362 remains historical",spec.retained_audit.artifact.id===17971991313&&spec.retained_audit.artifact.bytes===6125726744&&spec.retained_audit.binding_record.computed_git_blob==="f4ef777858bb982a2f50d2ae79b96e92311de8b1"&&spec.retained_audit.regular_files===413&&spec.retained_audit.payload_files===412&&spec.retained_audit.native_admission_record===null);
  const producer=body(input.references.f93p_producer),ps=JSON.parse(body(input.references.f93p_producer_spec));
  const pn=body(input.references.f93p_native_producer),pns=JSON.parse(body(input.references.f93p_native_producer_scope)),pnt=JSON.parse(body(input.references.f93p_native_producer_template));
  ok("final full34 producer source pins",spec.producer.host.computed_git_blob==="e6ba04880bc55518bbc2355fae5b8d9a1977a492"&&spec.producer.spec.computed_git_blob==="d5ba308d58939c82181c8f953b77e2a52179533f"&&spec.producer.workflow.computed_git_blob==="9235667cdf321f797558b417beb310f14a71c6b2"&&spec.producer.selector.computed_git_blob==="bcea0fbdf3240ea9eec8af1d7d44ac4aaf63e9dc");
  const expectedSources=Object.fromEntries(ps.source_files.map(r=>[r.path,pin(r)]));
  expectedSources[ps.workflow.controller_path]=pin(spec.producer.host);
  expectedSources[ps.workflow.spec_path]=pin(spec.producer.spec);
  expectedSources[ps.workflow.inactive_path]=pin(spec.producer.workflow);
  expectedSources[ps.workflow.companion_path]=pin(spec.producer.selector);
  expectedSources[ps.parent.root_custody_review_file]=pin(ps.parent.root_custody_review_record);
  ok("all26 exact full34 source records",Object.keys(expectedSources).length===26&&same(spec.producer.source_records,expectedSources));
  ok("historical audit metadata from final producer",["source_commit","base_commit","run_id","job_id","attempt","artifact"].every(k=>same(spec.retained_audit[k],ps.parent[k]))&&same(spec.retained_audit.binding_record,ps.parent.primary_binding_record)&&spec.retained_audit.payload_files===ps.parent.primary_payload_files&&same(spec.retained_audit.native_attempt_record,ps.parent.observed_native_attempt_record)&&same(spec.retained_audit.native_acceptance_record,ps.parent.observed_acceptance_record));
  ok("historical producer and route literal",same(spec.audit_producer,oldspec.producer)&&same(spec.audit_producer_native,oldspec.producer_native)&&spec.parent.output_prefix===ps.paths.output_directory+"/"&&spec.producer.whole_audit_member===ps.paths.archive);
  ok("full34 native contract literal",same(spec.producer_native.controller,pin(ps.component.controller))&&same(spec.producer_native.scope,pin(ps.component.spec))&&same(spec.producer_native.binding_template,pin(ps.component.binding_template))&&same(spec.producer.native_scope,ps.component.unchanged_scope)&&same(spec.producer.native_group_caps,pns.native_group_caps)&&same(spec.producer.native_prior_debits,pns.native_prior_debits));
  ok("current/materialized full34 template joins",pnt.state==="INACTIVE_ACTUAL349_NEXT18_BOUND_CURRENT_FULL34_UNBOUND"&&pnt.supplier_mode==="RESTORE_ACCEPTED27_BUILD_FULL34"&&same(spec.producer.materialized_binding_fields,["input_root","runtime_root","whole_current_carrier_custody"]));
  contains("producer source/current binding provenance",producer,['records[spec["parent"]["root_custody_review_file"]] = review_record','state="ROOT_BOUND_ACCEPTED_NEXT18_PARENT27_FOR_FULL34"','binding.update(input_root=str(prepared.root), runtime_root=str(prepared.runtime),\n                           whole_current_carrier_custody=str(prepared.archive))','"whole_audit_member":spec["paths"]["archive"] if verified else None','"selected_scope":spec["component"]["unchanged_scope"]']);
  contains("producer validation fields exist",producer,['"authenticated_regular_files":len(members),"authenticated_payload_files":len(files)','"audit_objects_installed":0,"remaining3_objects_installed":0','"status":"WHOLE_AUDIT_PRIMARY_VIRTUAL356_AND352_EXACT_ACCEPTED349_AUTHENTICATED"','"whole_current_primary_record":self.archive_record','"primary_binding_record":self.parent_binding_record']);
  contains("native full34 actual outcome fields exist",pn,['"partial_object_presence_is_not_acceptance": True','"retained_prefix_native_runs": 0','"native_prior_debits": self.scope["native_prior_debits"]','"native_group_caps": self.scope["native_group_caps"]','"fresh_module_count": 2, "fresh_full_endpoint_count": 2','"final_context_objects": 29, "final_context_files": 72']);
  const outer=method(host,"    def authenticate_parent","    def authenticate_retained_audit");
  contains("all full34 bytes and inventory",outer,['set(members) == {prefix+name for name in files}|{bname}','complete_record(record,"full34 "+name)','expanded == sum(info.file_size for info in members.values())','self.stream_member(archive,members[prefix+name],files[name],destination)','{name for name in files if name.startswith("source/")} == set(source_names)','len(braw)+sum(files[name]["bytes"] for name in selected) <= lim["selected_metadata_bytes"]']);
  contains("full34 source/raw job/control joins",outer,['source["source_records"] == producer["source_records"]','expected_record(job["raw_metadata_record"],files["metadata/current-jobs.original.json"]','observed["status"] == "in_progress"','result["status"] == outcome["host_status"]','result["request_counts"] == counts','current_binding[key] == p[key]','set(template) == set(current_binding) == set(materialized_binding)','Only three literal materialization fields may change','validation[key] == audit[key]','p["native_acceptance_record"] is not None']);
  contains("whole virtual audit route",outer,['with archive.open(members[prefix+whole],"r") as stream:','reader=h.TimedSeekReader(stream,files[whole]["bytes"],self.remaining)','with zipfile.ZipFile(reader,"r") as retained:','self.authenticate_retained_audit(retained,files[whole])','expected_record(self.compact_record,files[compact]']);
  ok("no audit archive destination",!outer.includes('self.out/"original/current-audit-primary.zip"')&&!outer.includes('self.out/"original/current356-primary.zip"'));
  const inner=method(host,"    def authenticate_retained_audit","    def read_nested_compact");
  contains("retained audit validation separate",inner,['self.spec["retained_audit"],self.spec["audit_producer"]','lim["audit_zip_entries"],lim["audit_expanded_bytes"]','set(members) == {prefix+name for name in files}|{bname}','self.stream_member(archive,members[prefix+name],files[name],destination)','source["source_records"] == producer["source_records"]','current_raw == materialized_raw','self.spec["audit_producer_native"]','self.read_nested_compact(archive,members[prefix+whole],files[whole])','receipts/retained-audit-validation.json']);
  ok("retained audit has no endpoint or own archive copy",!inner.includes("self.acquire")&&!inner.includes("ZipFile(path")&&!inner.includes('self.spec["parent"]'));
  ok("virtual356 CompactInput leaf reader unchanged",method(host,"    def read_nested_compact","    def component_binding")===method(oldhost,"    def read_nested_compact","    def component_binding"));
  ok("native input binding unchanged",method(host,"    def component_binding","    def execute_component")===method(oldhost,"    def component_binding","    def execute_component"));
  ok("native execute only protected-carrier label differs",method(host,"    def execute_component","    def run")===method(oldhost,"    def execute_component","    def run").replace("protected sole current audit primary","protected sole current full34 primary"));
  ok("binding exporter unchanged",method(host,"def export_original_component_bindings","def collect")===method(oldhost,"def export_original_component_bindings","def collect"));
  contains("protected sole primary plus exact CompactInput",host,['prepared.authenticate().materialize_runtime()','gate=self.component.FoundationFull93(self.scope,self.scope_raw,active,active_raw,prepared)','gate.protected_inputs[str(outer)]=protected','self.component.check_binding(binding,self.scope)']);
  ok("native49 and separate2 export",spec.output_raw_contract.native_success_files===49&&spec.output_raw_contract.separate_host_binding_files===2&&same(spec.output_raw_contract.native_stage_names,["01-compile","02-replay","03-audit","04-compile","05-replay","06-audit"])&&spec.host_binding_export.native_raw_members_added===0);
  ok("binding byte bounds unchanged",["per_file_bytes","total_original_bytes","console_bytes","chunk_raw_bytes","chunk_base64_bytes","wall_seconds","first_transfer_id","maximum_files"].every(k=>spec.host_binding_export[k]===oldspec.host_binding_export[k]));
  contains("honest failure and complete current custody",host,['gate.close_receipt(failure)','self.component_closed=True','"PARTIAL_OUTPUT_INVENTORY"','"UNVERIFIED_DIAGNOSTIC_BYTES"','"whole_current_full34_verified":verified','"retained_audit_artifact":spec["retained_audit"]["artifact"]','"native_acceptance_claimed_by_collector":False','"optional_companion_selected":False','collect(spec);return 0']);
  contains("workflow pins and finite execution",workflow,[hr.body_ref,sr.body_ref,"timeout-minutes: 90","ulimit -v 8388608","include-hidden-files: true","compression-level: 0","if: always()","persist-credentials: false",spec.workflow.active_path]);
  ok("workflow sole primary upload",(workflow.match(/uses: actions\/upload-artifact@v4/g)||[]).length===1&&!workflow.includes("contents: write")&&!workflow.includes("actions: write")&&!workflow.includes("issues: write"));
  ok("Python lexical delimiters only",lexical(host)&&!host.includes("\t"));
  ok("no AST/native execution misstatement",input.unavailable_python_ast.status==="UNAVAILABLE_NO_SELECTED_EXECUTION_ENVIRONMENT"&&input.unavailable_python_ast.runtime_invocations===0);
  return {schema:"p196-foundation-full93-post-full34-source-checks-v1",status:"PASS_SOURCE_ONLY_NO_ACTUAL_INVOCATION",checks_passed:checks.length,checks_failed:0,checks,
    selected:{controller:pin(hr.record),spec:pin(sr.record),workflow:pin(wr.record),activation:pin(ar.record)},
    inverse:input.inverse.counts,scope:{modules:2,endpoints:3,arguments:93,stages:6,parent_objects:25,parent_files:60,initial_files:64,final_objects:27,final_files:66,native_originals:49,host_binding_originals:2},
    actions:input.actions,qualification:["Only this changed source and exact field contracts were checked; prior376 and proof/native suites were not invoked.","Python AST/source execution remains unavailable in this authoring environment; exact workflow preflight must parse all selected Python before any intake.","Future full34/current execution authority stays NULL. Historical audit362/container bytes remain unacquired.","This author also authored the immutable full93 native component and direct-audit host; this is an author check, not an independent peer."]};
}
