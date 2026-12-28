function verifyFoundation177Current403HostSource(I,U){
  const checks=[];
  const req=(value,label)=>{checks.push({check:label,passed:value===true});return value===true;};
  const canon=v=>JSON.stringify(v&&typeof v==="object"?Array.isArray(v)?v.map(x=>JSON.parse(canon(x))):Object.fromEntries(Object.keys(v).sort().map(k=>[k,JSON.parse(canon(v[k]))])):v);
  const eq=(a,b)=>canon(a)===canon(b);
  const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
  const hash=s=>U.rawIdentity(U.utf8Encode(s,33554432));
  const auth=(w,label)=>{
    req(w&&typeof w.body==="string"&&w.record&&eq(hash(w.body),pin(w.record)),label+" complete byte identity");
    return w.body;
  };
  const parse=(w,label)=>JSON.parse(auth(w,label));
  const S=I.selected,H=auth(S.host,"selected host"),P=parse(S.spec,"selected spec"),
        W=auth(S.workflow,"selected workflow"),A=parse(S.inactive,"selected inactive"),API=parse(S.api,"selected API");
  req(I.schema==="p196-foundation177-current403-complete-host-source-input-v1"&&I.status==="SOURCE_ONLY_NO_EXECUTION_ORIGINALS","source-only input");
  req(eq(hash(JSON.stringify(I.inverse,null,2)+"\n"),I.inverse_record),"complete inverse record");
  req(I.utility.record.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa","literal original byte utility");
  auth(I.utility,"byte utility");
  const inv=I.inverse,pool=inv.complete_source_pool;
  for(const [git,w] of Object.entries(pool)){auth(w,"inverse pool "+git);req(git===w.record.computed_git_blob,"pool key "+git);}
  let positions=0,stages=0;
  for(const derivation of inv.derivations){
    let previous=derivation.before;
    for(const stage of derivation.stages){
      stages++;positions+=stage.edits.length;
      req(eq(stage.before,previous),derivation.role+" stage chain "+stages);
      let before=pool[stage.before.computed_git_blob].body;
      const edits=[...stage.edits].sort((a,b)=>a.position-b.position);
      let end=-1,shift=0;const reversed=[];
      for(const e of edits){
        req(Number.isInteger(e.position)&&e.position>=0&&e.position>=end&&before.slice(e.position,e.position+e.old.length)===e.old,"exact positioned edit "+stages+":"+e.position);
        end=e.position+e.old.length;reversed.push({position:e.position+shift,old:e.new,new:e.old});shift+=e.new.length-e.old.length;
      }
      let after=before;for(const e of [...edits].reverse())after=after.slice(0,e.position)+e.new+after.slice(e.position+e.old.length);
      req(after===pool[stage.after.computed_git_blob].body,"whole forward stage "+stages);
      let back=after;for(const e of reversed.reverse())back=back.slice(0,e.position)+e.new+back.slice(e.position+e.old.length);
      req(back===before,"whole inverse stage "+stages);previous=stage.after;
    }
    req(eq(previous,derivation.after),"final derivation "+derivation.role);
  }
  req(stages===42&&positions===185&&inv.runtime_pairs.length===48,"complete48/42/185 inverse dimensions");
  req(inv.component_proof_bytes_changed===0,"no native proof/source rewriting");
  const rt=I.runtime_files;
  req(Object.keys(rt).length===48&&P.source_files.length===44&&P.source_file_count===44&&P.source_preflight_count===47&&P.source_runtime_file_count===48,"exact44/47/48 source closure");
  for(const [path,w] of Object.entries(rt)){auth(w,"runtime "+path);req(!path.includes("..")&&!path.startsWith("/"),"safe runtime source path "+path);}
  for(const row of P.source_files)req(rt[row.path]&&eq(pin(row),pin(rt[row.path].record)),"declared supplied source "+row.path);
  for(const pair of inv.runtime_pairs){
    req(rt[pair.path]&&eq(pair.after,rt[pair.path].record),"whole runtime inverse row "+pair.path);
    req(pair.operation==="PRESERVE_EXACT_EXISTING_NATIVE_FILE"?eq(pair.before,pair.after):pair.operation==="CREATE_EXACT_NEW_OUTER_SOURCE_FILE"&&pair.before===null,"explicit unchanged/create semantics "+pair.path);
  }
  const R=path=>JSON.parse(rt[path].body);
  const nativeDir=P.component.directory;
  const N=R(nativeDir+"/scope.json"),NI=R(nativeDir+"/run-binding.inactive.json"),NC=rt[nativeDir+"/"+P.component.module_file];
  req(eq(NC.record,P.component.controller)&&eq(rt[nativeDir+"/scope.json"].record,P.component.scope)&&eq(rt[nativeDir+"/run-binding.inactive.json"].record,P.component.inactive_binding),"literal native selected trio");
  req(P.component.controller.computed_git_blob==="838fb7e602899c3e2b496f7e866ccf09c5e5774f"&&P.component.scope.computed_git_blob==="3f6d9baed545a434669d22cdf5c7a9120bd1bebd"&&P.component.inactive_binding.computed_git_blob==="77352204b40ecda1ee3faba765414ac8c6964351","frozen native identity constants");
  const na=parse(I.native.api,"native API"),oc=parse(I.native.output_contract,"native output contract");
  auth(I.native.index,"native source index");const nr=parse(I.native.author_review,"native source author review");parse(I.native.root_integration,"Root52 historical source integration");
  req(eq(na.counts,N.counts)&&eq(na.selected,{controller:P.component.controller,scope:P.component.scope,inactive:P.component.inactive_binding})&&na.class_name==="Foundation177AndRelaxedWitness","native API same literal source");
  req(eq(N.counts,P.component.native_counts)&&N.targets.length===6&&N.infrastructure.length===0,"six fixed Foundation-only targets");
  req(eq(N.targets.map(r=>r.full_statements.map(x=>x.explicit_arguments)),[[10,21,12,11,15],[14],[7],[30,31],[26],[0,0]]),"exact12 callers177 arguments, witness last");
  req(N.targets.reduce((n,r)=>n+r.full_statements.length,0)===12&&N.targets.reduce((n,r)=>n+r.primary_explicit_arguments,0)===177,"exact full interface totals");
  req(N.targets[2].source_axiom_endpoints.length===0&&N.targets[2].source_axiom_query_status==="NOT_QUERIED"&&!rt[nativeDir+"/"+N.targets[2].source.path].body.includes("#print"),"NG7 original source remains NOT_QUERIED");
  req(N.targets[5].source.git_blob==="fe4d806fad2299f4486dd56a380b9249c967dca4"&&N.targets[5].audit.git_blob==="6d5067075b0747cfbfd93f77ab46480ec218f2d4","relaxed witness literal and last");
  for(const row of N.targets){
    req(eq(row.imports,["P196.Foundations.LychrelDigitSums"]),"sole accepted Foundation import "+row.module);
    for(const role of ["source","audit"])req(eq(pin(row[role]),pin(rt[nativeDir+"/"+row[role].path].record)),"exact selected "+role+" "+row.module);
  }
  req(eq(N.runtime,P.runtime)&&eq(N.limits,P.native_limits)&&eq(N.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&eq(P.native_group_caps,N.native_group_caps)&&eq(N.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0})&&eq(P.native_prior_debits,N.prior_native_costs),"literal R95 and separate zero-prior1200 group");
  req(eq(N.foundation_context,P.foundation.context)&&Object.keys(N.foundation_context).length===2&&eq(N.foundation_authority.record,P.foundation.authority_record),"only exact Foundation source/object");
  req(eq(N.foundation_copy_contract,Object.fromEntries(["schema","status","required_fields","qualification"].map(k=>[k,P.foundation_copy_contract[k]])))&&P.foundation_copy_contract.required_fields.length===30,"exact copy30 current runtime provenance");
  req(eq(Object.keys(NI).sort(),P.component.binding_keys.slice().sort())&&P.component.binding_keys.length===23,"literal native binding23");
  req(N.counts.initial_context_objects===1&&N.counts.initial_context_files===14&&N.counts.final_context_objects===7&&N.counts.final_context_files===20,"strict1/2 to1/14 to7/20");
  req(P.output_raw_contract.native_members===121&&P.output_raw_contract.separate_originals===2&&P.output_raw_contract.extra_native_members.length===3&&18*6+2*5+3===121,"derived121 original output count");
  req(eq(P.output_raw_contract.extra_native_members,N.output_contract.extra_native_members)&&na.output.success_raw_count===121,"literal extra receipt names");


  const p=P.parent,root=R(p.runtime_authority_file),peer=R(p.independent_review_file),context=R(p.reusable_context_file);
  req(root.schema==="p196-root179-actual403-final-scoped-native-admission-v1"&&root.status==="ROOT_AND_INDEPENDENT_ADMISSION_CLOSED_ONE_FULL5_ENDPOINT","final genuine403 Root authority");
  req(peer.schema==="p196-actual403-scoped-independent-acceptance-review-v1"&&peer.result.passed===true&&peer.result.check_count===3264,"literal independent403 source authority");
  req(eq(root.execution,{source_commit:p.source_commit,base_commit:p.base_commit,run_id:p.run_id,job_id:p.job_id,attempt:1,terminal_outcome:"SUCCESS"})&&eq(peer.execution,root.execution)&&eq(context.execution,root.execution),"all historical403 execution fields");
  req(eq(root.current_output_artifact,{...p.artifact,name:p.artifact_name})&&eq(root.current_complete_binding_record,p.primary_binding_record)&&eq(root.independent_review,p.independent_review_record)&&eq(root.reusable_context_record,p.reusable_context_record),"genuine artifact, binding and authority joins");
  req(p.artifact.id===17998747266&&p.artifact.bytes===4330557815&&p.artifact.sha256==="43ecdb13fa134f4a62fea80b67313a8f8a21c586fdc6062aacd4a88daf198acf"&&p.artifact_name==="actual196-last1-after-full28-52167261281-1","sole current403 exact transport identity and name");
  req(p.payload_files===581&&p.regular_files===582&&p.archive_body_held===false&&p.binding_body_held===false,"whole582 inventory required, body currently unrequested");
  req(root.current_output_archive_requests===0&&root.current_output_archive_body_held===false&&root.native_processes_by_adoption===0&&root.proof_reruns===0,"reuse saved403 authority without repeats");
  const bc=m=>Object.fromEntries(Object.entries(m).map(([k,v])=>[k,pin(v)]));
  const ac=P.parent_context_custody.accepted403,old=P.parent_context_custody.accepted399;
  req(eq(bc(root.accepted_context),bc(ac.context))&&Object.keys(ac.context).length===11&&Object.keys(old.context).length===8,"separate exact403/399 contexts");
  req(eq(bc(root.complete_original_final_epoch),bc(ac.context))&&eq(root.original_final_stage_record,ac.original_final_stage_record)&&eq(root.original_acceptance_record,ac.original_acceptance_record),"whole403 original epoch and final receipt pins");
  req(Object.values(root.complete_original_final_epoch).every(v=>Object.keys(v).length===10)&&Object.values(root.complete_original_final_epoch).some(v=>v.ctime_ns&&v.ctime_ns.$p196_json_number==="unsafe-integer"),"complete lossless original epoch retained");
  for(const [name,r] of Object.entries(P.foundation.context))req(eq(pin(ac.context[name]),pin(r)),"current403 Foundation subset "+name);
  req(p.native_acceptance_required===false&&p.accepted_parent_context_is_custody_only===true&&root.full28_costs_included===false,"past target evidence is not new native input or cost");
  const meta=Object.fromEntries(Object.entries(p.original_metadata).map(([k,row])=>[k,R(row.path)]));
  req(Object.keys(meta).length===4,"four literal saved parent control originals");
  const run=meta["terminal-run"],jobs=meta["terminal-jobs"],artifacts=meta["artifact-metadata"],activation=meta.activation;
  req(run.id===p.run_id&&run.head_sha===p.source_commit&&run.status==="completed"&&run.conclusion==="success"&&run.run_attempt===1,"genuine403 terminal run");
  req(jobs.total_count===1&&jobs.jobs.length===1&&jobs.jobs[0].id===p.job_id&&jobs.jobs[0].run_id===p.run_id&&jobs.jobs[0].head_sha===p.source_commit&&jobs.jobs[0].run_attempt===1&&jobs.jobs[0].conclusion==="success","genuine403 terminal job");
  req(artifacts.total_count===1&&artifacts.artifacts.length===1&&artifacts.artifacts[0].id===p.artifact.id&&artifacts.artifacts[0].name===p.artifact_name&&artifacts.artifacts[0].size_in_bytes===p.artifact.bytes&&artifacts.artifacts[0].digest==="sha256:"+p.artifact.sha256,"genuine403 sole artifact metadata");
  req(activation.base_commit===p.base_commit&&activation.controller_git_blob===P.producer.host.computed_git_blob&&activation.spec_git_blob===P.producer.spec.computed_git_blob,"past403 activation pins");
  const producerPath=P.workflow.packet_directory+"/producer/current403-spec.original.json",producer=R(producerPath),prod=P.producer;
  const sourceMap=Object.fromEntries(producer.source_files.map(r=>[r.path,pin(r)]));
  sourceMap[producer.workflow.controller_path]=prod.host;sourceMap[producer.workflow.spec_path]=prod.spec;
  sourceMap[producer.workflow.inactive_path]=prod.source_records[producer.workflow.inactive_path];
  req(eq(sourceMap,prod.source_records)&&Object.keys(sourceMap).length===36&&eq(producer.workflow,prod.workflow),"exact parent36 flattened source map");
  req(prod.host.computed_git_blob==="4f245468d8a9133b48d14684b5a69be88ba8685f"&&prod.spec.computed_git_blob==="96bb08b38b059c9d605946ce5e5dfeffbe0d7645"&&prod.source_records[producer.workflow.inactive_path].computed_git_blob==="a795ae8eb3c1a55176079ef5f4c513bc1a239e10","literal successful403 writer");
  req(eq(producer.runtime,P.runtime)&&producer.paths.output_directory+"/"===p.archive_prefix,"literal direct runtime and output paths");
  req(Object.keys(prod.original_native_records).length===31&&Object.keys(prod.original_binding_records).length===2,"all31+2 historical originals included");
  for(const [name,r] of Object.entries(prod.original_native_records))req(Number.isInteger(r.bytes)&&r.bytes>=0&&/^[0-9a-f]{40}$/.test(pin(r).computed_git_blob)&&/^[0-9a-f]{64}$/.test(r.sha256),"whole original403 native record "+name);
  const actualOuter=parse(I.historical_original_field_joins.actual403_outer_result,"saved Root403 outer result");
  auth(I.historical_original_field_joins.actual403_native_input,"saved original403 native input");
  const parentNative=auth(I.historical_original_field_joins.actual403_native_controller,"literal last1 producer");
  req(parentNative.includes('"schema": "p196-actual196-last1-scoped-acceptance-v1"')&&parentNative.includes('"final_context_objects": 4')&&parentNative.includes('"final_context_files": 11'),"last1 acceptance fields checked from literal producer");
  req(eq(actualOuter.native_raw_records,prod.original_native_records),"historical31 record table derives from genuine saved Root output");
  req(P.state==="ROOT_BOUND_CURRENT403_FOUNDATION_FOR_177_RELAXED_WITNESS"&&P.root_authority_source_pending===false&&P.component_source_files_pending===false,"entry state predicate applies to exact selected spec");
  req(A.state==="INACTIVE_SOURCE_ONLY"&&A.base_commit===null&&A.root_host_review===null&&A.fresh_carrier_clearance===null,"current activation review/base/clearance remain NULL");
  req(Object.values(P.future).every(v=>v===null)&&Object.values(API.future).every(v=>v===null),"all future actual outputs remain NULL");
  req(A.spec_git_blob===S.spec.record.computed_git_blob&&A.controller_git_blob===S.host.record.computed_git_blob&&A.workflow_git_blob===S.workflow.record.computed_git_blob&&A.parent_artifact_id===p.artifact.id,"inactive dependent pins");
  req(H.includes('SPEC_GIT = "'+S.spec.record.computed_git_blob+'"')&&W.includes('"'+S.spec.record.computed_git_blob+'"')&&W.includes('"'+S.host.record.computed_git_blob+'"'),"whole host/spec/workflow pin chain");
  req(eq(API.selected,{host:S.host.record,spec:S.spec.record,workflow:S.workflow.record,inactive:S.inactive.record}),"exact API selected quartet");


  const span=(start,end)=>{const a=H.indexOf(start),b=end?H.indexOf(end,a+start.length):H.length;req(a>=0&&b>a,"source method boundary "+start);return H.slice(a,b);};
  const has=(body,need,label)=>req(need.every(t=>body.includes(t)),label);
  const load=span("def load_spec():","def require_parent(spec):"),entry=span("def require_parent(spec):","def validate_runtime_authority("),
        pre=span("def source_preflight(","class Foundation177Current403Host"),
        acquire=span("    def authenticate_current403(","    def validate_preserved_current403("),
        validation=span("    def validate_preserved_current403(","    def validate_accepted_context_custody("),
        runtime=span("    def materialize_runtime(","    def prepare_direct_inputs("),
        execute=span("    def execute_component(","    def run(self):"),
        retire=span("def retire_verified_runtime_scratch(","def collect(spec):"),
        collect=span("def collect(spec):","def compact_json("),
        prefix=span("def compact_worker_prefix(","def compact_selection("),
        selection=span("def compact_selection(","def compact_zip_member("),
        write=span("def compact_zip_member(","def verify_compact_zip("),
        readback=span("def verify_compact_zip(","def compact(spec):"),
        compact=span("def compact(spec):","def main():");
  has(load,['"ROOT_BOUND_CURRENT403_FOUNDATION_FOR_177_RELAXED_WITNESS"','lim["minimum_free_bytes_before_intake"] == 8589934592','lim["collection_total_bytes"] == 6442450944','compact["max_archive_bytes"] == 2147483648'],"source entry pins finite actual403 and compact caps");
  has(entry,['spec["state"] == "ROOT_BOUND_CURRENT403_FOUNDATION_FOR_177_RELAXED_WITNESS"','p["payload_files"] == 581','p["regular_files"] == 582','c["class_name"] == "Foundation177AndRelaxedWitness"'],"applicable bound parent state,582 files and exact native class");
  has(pre,["require_parent(spec)",'state="INACTIVE_SOURCE_ONLY",base_commit=None','root_host_review=None,fresh_carrier_clearance=None','len(records) == spec["source_preflight_count"]','expected_sources == spec["producer"]["source_records"]','scope["runtime"] == spec["runtime"]','observed_free_bytes = shutil.disk_usage(tmp).free'],"pre-intake exact parent/source/delta and actual disk gate");
  has(pre,['ast.parse(own_raw.decode("utf-8")','ast.parse(body.decode("utf-8")','{"foundation-context/"+name for name in spec["foundation"]["context"]}|{"foundation-copy.original.json"}'],"scheduled Python source parsing and exact three-file interface");
  has(acquire,['b["current_full28_parent_artifact"]','b["whole_current_full28_verified"]','b["original_full28_binding"]','prod["original_native_records"]','prod["original_binding_records"]','self.stream_member('],"literal previous producer roles and whole inventory stream authentication");
  has(validation,['"current_full28_authenticated"','"whole_current_full28_record"','prod["input_validation_member"]'],"literal preserved403 result and input validation roles");
  req(prod.input_validation_member==="receipts/host-accepted395-input-validation.json","literal producer input-validation member selected through its exact spec field");
  has(runtime,['manifest_record["sha256"] == self.spec["runtime"]["manifest_sha256"]','expanded_bytes = sum(x["bytes"] for x in regular)','tar_bytes = tar_entries[0].file_size','required_free = (expanded_bytes+tar_bytes+self.spec["limits"]["collection_total_bytes"]','observed_free = shutil.disk_usage(self.tmp).free','observed_free >= required_free','adapter.extract_runtime(runtime_path)'],"genuine local manifest totals and observed free space before runtime extraction");
  req(runtime.indexOf("observed_free >= required_free")<runtime.indexOf("adapter.extract_runtime(runtime_path)"),"manifest-derived free-space rejection precedes extraction");
  req(P.output_budget.runtime_expanded_bytes_observed===null&&P.output_budget.projected_peak_bytes===null&&P.output_budget.storage_phases.native_after_manifest.exact_expanded_file_bytes===null,"unknown expanded size is not represented as observed");
  req(P.limits.runtime_total_file_bytes===8589934592&&P.output_budget.pre_intake_required_reserve_bytes===8250195968&&P.limits.minimum_free_bytes_before_intake>=P.output_budget.pre_intake_required_reserve_bytes,"8GiB is extraction ceiling; known pre-intake reserve is sufficient by arithmetic");
  req(Object.values(P.output_budget.storage_phases.before_intake).reduce((a,b)=>a+b,0)===P.output_budget.pre_intake_required_reserve_bytes,"exact known parent/R95/staging/safety reserve sum");
  req(P.output_budget.storage_phases.after_verified_runtime_retirement.primary_zip_created_by_host===0&&P.output_budget.storage_phases.after_verified_runtime_retirement.primary_payload_cap===6442450944,"no nonexistent extra primary ZIP reserved");
  has(execute,["self.component.Foundation177AndRelaxedWitness(self.scope,self.scope_raw,binding,raw)","gate.run()","gate.close_receipt(failure)","len(expected_raw) == 121",'range(1,19)','"Whole current403 after native close"'],"literal native invocation and complete121 output boundary");
  has(retire,['host.get("component_closed") is not True','"COMPLETE_PINNED4672_RUNTIME_MATERIALIZED"','materialization["expanded_regular_bytes"]','observed == leaves|extra','file_record(runtime/relative,row["bytes"]','os.readlink(path) == row["target"]','shutil.rmtree(runtime)','"Retained original R95 after scratch retirement"'],"retirement verifies full literal4672 inventory before removing only owned expansion");
  req(retire.indexOf("observed == leaves|extra")<retire.indexOf("shutil.rmtree(runtime)")&&retire.indexOf("shutil.rmtree(runtime)")<retire.indexOf('"Retained original R95 after scratch retirement"'),"immutable full runtime check, retirement, retained-ZIP confirmation ordered");
  has(collect,['retire_verified_runtime_scratch(spec,out,remaining)','"observed_runtime_space_plan"','"observed_runtime_retirement"','"PARTIAL_OUTPUT_INVENTORY"','"reusable_compact_created_by_collector":False','"current_primary_zip_created_by_host":False'],"primary owns actual space/retirement receipts and partial custody");
  req(collect.indexOf("retire_verified_runtime_scratch(spec,out,remaining)")<collect.indexOf('result = {'),"retirement receipt precedes final primary inventory");
  const exportCode=span("def export_original_component_binding(","def retire_verified_runtime_scratch(");
  has(exportCode,['"FOUNDATION177_HOST_BINDING"','9800000000','12288','16384','1048576','2097152','4194304','"missing_originals": missing','"native_raw_members_added": 0'],"two separate bounded genuine binding/copy originals");
  req(P.host_binding_export.first_transfer_id===9800000000&&eq(P.host_binding_export.members,["receipts/current-component-binding.json","receipts/foundation-copy.original.json"])&&P.host_binding_export.native_raw_members_added===0,"fixed separate original transfer IDs and membership");
  has(prefix,['set(accepted) == {r["module"] for r in targets[:len(accepted)]}','stage["process"] == process','process["returncode"] == 0','process["raw_streams_complete"] is True','stage["context_before"] == previous_after and after == previous_after','"failed_or_unaccepted_object_members_excluded"','"completed_prefix_requires_separate_root_and_peer_admission":True'],"compact accepts only contiguous complete original triples as worker evidence");
  has(selection,['"unverified_diagnostic_files"','retirement["retired"] is True','"child/context/"+row["context_source"]','"child/context/"+row["context_audit"]','"Historical archives are excluded from compact"','spec["paths"]["archive"] not in selected','"source/"+path.replace("/","__")','"parent403/context-original/"','"parent399/context-original/"'],"compact preserves exact source layouts and separate admitted contexts, excludes whole archives");
  has(write,["os.O_RDONLY|os.O_NOFOLLOW","h.fingerprint(before) == h.fingerprint(after_fd) == h.fingerprint(after)","zipfile.ZIP_STORED","expected_record(record,expected","archive.fp.tell() <= maximum"],"compact file stream preserves whole byte hashes and source epochs");
  has(readback,["len({x.filename for x in entries}) == len(entries)","{x.filename for x in entries} == set(expected_files)","archive.open(item","expected_record(","h.fingerprint(before) == h.fingerprint(path.lstat())"],"ZIP complete exact member readback includes all original payload bytes");
  has(compact,['report["primary_upload_outcome"] == "success"','"current_primary_artifact":None','"compact_artifact":None','"creation_only_upload_allowed":True','"created":False','"usable_compact":False','"new_mathematical_credit":0','verify_compact_zip(','partial.rename(final)','partial.unlink()'],"post-primary compact uses actual creation observations and honest omissions");
  req(compact.indexOf("verify_compact_zip(")<compact.indexOf("partial.rename(final)"),"only whole verified compact becomes the fixed upload ZIP");
  req(W.indexOf("id: primary")<W.indexOf("id: compact")&&W.indexOf("id: compact")<W.indexOf("id: compact_upload"),"primary upload precedes compact build and upload");
  req((W.match(/continue-on-error: true/g)||[]).length===2&&W.includes("if-no-files-found: warn")&&W.includes("foundation177-reusable.zip")&&W.includes("compact-creation.json"),"optional fixed two-path compact upload permits creation-only outcome");
  req(eq(API.compact.creation_only_statuses,["OMITTED_NO_REUSABLE_COMPACT","FAILED_REUSABLE_COMPACT_CREATION"])&&API.compact.creation_only_artifact_may_exist===true&&API.compact.artifact_existence_implies_usable_zip===false,"API does not infer a reusable ZIP from artifact presence");
  req(API.native_actual_bridge.reader==="4118b7eb964043d9d51eb055e49aa0d3c87964e9"&&API.native_actual_bridge.external_fields===22&&API.native_actual_bridge.native_originals===121&&API.native_actual_bridge.separate_originals===2,"literal independent native22 bridge remains separate");
  req(I.operations.author_source_gate===0&&Object.values(I.operations).every(n=>n===0),"all supplied execution counters are source-only zeros");
  req(I.observation_boundary.python_runtime_invoked===false&&I.observation_boundary.python_ast_not_executed_in_author_environment===true,"no unsupported Python execution claim");
  const failed=checks.filter(c=>!c.passed);
  return {schema:"p196-foundation177-current403-host-author-source-checks-v1",status:failed.length?"FAIL_SOURCE_ONLY":"PASS_COMPLETE_SOURCE_DATA_INVERSE",passed:failed.length===0,selected:Object.fromEntries(["host","spec","workflow","inactive"].map(k=>[k,S[k].record])),dimensions:{runtime_files:48,supplied_source_files:44,source_preflight_files:47,inverse_derivations:5,inverse_stages:stages,inverse_positions:positions,native_modules:6,native_endpoints:12,native_arguments:177,native_stages:18,native_raw:121,separate_originals:2},failed,checks,operations:{new_author_source_gate:1,old_gates:0,native:0,actual_reader:0,decoder:0,fixture:0,provider_original_requests:0,reference_mutations:0},qualification:"Source/byte/inverse gate only. No host, native, archive, decoder, or synthetic-current output was executed. Configured reserves are distinct from future actual free-space and manifest observations.",check_count:checks.length};
}
