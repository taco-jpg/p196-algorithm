function verifyFull93RecoveryHostIndependent(input,U) {
  "use strict";
  const checks=[], cache=new Map();
  function canonical(x) { if(Array.isArray(x))return "["+x.map(canonical).join(",")+"]"; if(x&&typeof x==="object")return "{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",")+"}"; return JSON.stringify(x); }
  function check(name,ok,evidence) { checks.push({name,pass:ok===true,evidence:evidence===undefined?null:evidence}); }
  function equal(name,a,b) { check(name,canonical(a)===canonical(b)); }
  function record(x) { return {bytes:x.bytes,computed_git_blob:x.computed_git_blob||x.git_blob,sha256:x.sha256}; }
  function identity(body) { if(!cache.has(body))cache.set(body,U.rawIdentity(U.utf8Encode(body,33554432))); return cache.get(body); }
  function authenticated(name,wrapped) {
    if(!wrapped||typeof wrapped.body!=="string"||!wrapped.record)throw Error("Missing complete source "+name);
    equal(name+" complete bytes",identity(wrapped.body),record(wrapped.record));
    return wrapped.body;
  }
  function json(name,wrapped){return JSON.parse(authenticated(name,wrapped));}
  function includes(name,body,values) { for(const [i,v]of values.entries())check(name+" "+(i+1),body.includes(v),v); }
  function excludes(name,body,values) { for(const [i,v]of values.entries())check(name+" "+(i+1),!body.includes(v),v); }
  function ordered(name,body,values) { let p=-1,ok=true; for(const v of values){const n=body.indexOf(v,p+1);if(n<0){ok=false;break;}p=n;}check(name,ok,values); }
  function method(body,name) {
    const rows=body.split("\n"), re=new RegExp("^( *)def "+name+"\\(");
    const a=rows.findIndex(x=>re.test(x));if(a<0)throw Error("Missing method "+name);
    const indent=rows[a].match(re)[1].length;let b=rows.length;
    for(let n=a+1;n<rows.length;n++){const m=rows[n].match(/^( *)(?:def|class) /);if(m&&m[1].length<=indent){b=n;break;}}
    return rows.slice(a,b).join("\n").trimEnd();
  }
  const I=json("original complete author input",input.original_author_input);
  const A=json("historical author index",input.historical_author_index);
  const C=json("complete exporter correction inverse",input.correction_inverse);
  const V=json("complete original inverse",input.original_full_inverse);
  const F=json("selected final author index",input.selected_author_index);
  const R=json("selected author review",input.selected_author_review);
  const AC=json("selected author checks",input.selected_author_checks);
  const CT=json("selected final contract",input.selected_contract);
  authenticated("literal byte utility",input.utility);
  equal("fixed utility",input.utility.record.computed_git_blob,"1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  equal("historical author index pin",input.historical_author_index.record.computed_git_blob,input.expected.historical_author_index);
  equal("selected author index pin",input.selected_author_index.record.computed_git_blob,input.expected.selected_author_index);
  equal("correction inverse pin",input.correction_inverse.record.computed_git_blob,input.expected.correction_inverse);
  equal("original full inverse whole-byte pin",input.original_full_inverse.record,record(I.inverse_record));
  const inverseProjection={...V};delete inverseProjection.pool;
  equal("original inverse complete metadata projection",inverseProjection,I.inverse);
  equal("original inverse selected pin",I.inverse_record.computed_git_blob,input.expected.original_inverse);
  const pool={};
  for(const [label,source]of [["original",I.pool],["original inverse",V.pool],["correction",C.pool]]){
    for(const [sha,row]of Object.entries(source)){
      const id=identity(row.body);
      equal(label+" pool "+sha,id,record(row.record));equal(label+" pool name "+sha,id.computed_git_blob,sha);
      if(pool[sha])equal("overlapping complete body "+sha,pool[sha].body,row.body);
      pool[sha]=row;
    }
  }
  equal("original pool cardinality",Object.keys(I.pool).length,38);
  equal("correction pool cardinality",Object.keys(C.pool).length,7);
  function inverse(label,V,expectedPairs,expectedStages) {
    equal(label+" pair count",V.pairs.length,expectedPairs);
    let stages=0,literals=0;
    for(const [n,p]of V.pairs.entries()){
      let b=pool[p.before_ref]?.body;const a=pool[p.after_ref]?.body;
      check(label+" endpoints complete "+n,typeof b==="string"&&typeof a==="string");
      if(typeof b!=="string"||typeof a!=="string")throw Error("Incomplete inverse endpoints");
      equal(label+" before identity "+n,identity(b),record(p.before_record));
      equal(label+" after identity "+n,identity(a),record(p.after_record));
      const original=b;
      for(const [j,s]of p.stages.entries()){
        stages++;
        check(label+" position "+n+"/"+j,Number.isSafeInteger(s.position)&&s.position>=0&&s.position+s.deleted.length<=b.length);
        equal(label+" before stage "+n+"/"+j,identity(b),record(s.before));
        equal(label+" deletion "+n+"/"+j,b.slice(s.position,s.position+s.deleted.length),s.deleted);
        b=b.slice(0,s.position)+s.inserted+b.slice(s.position+s.deleted.length);
        equal(label+" after stage "+n+"/"+j,identity(b),record(s.after));
      }
      equal(label+" forward whole "+n,b,a);
      for(let j=p.stages.length-1;j>=0;j--){
        const s=p.stages[j];
        equal(label+" reverse insertion "+n+"/"+j,b.slice(s.position,s.position+s.inserted.length),s.inserted);
        b=b.slice(0,s.position)+s.deleted+b.slice(s.position+s.inserted.length);
      }
      equal(label+" reverse whole "+n,b,original);
      if(!p.stages.length){literals++;equal(label+" literal "+n,original,a);}
    }
    equal(label+" positioned spans",stages,expectedStages);
    equal(label+" declared stages",V.counts.stages,stages);
    equal(label+" declared positions",V.counts.positions,stages);
    return{pairs:V.pairs.length,stages,literals};
  }
  const oldInverse=inverse("original",I.inverse,15,49), correctionInverse=inverse("export correction",C,4,4);
  equal("literal inherited files",oldInverse.literals,11);equal("unchanged corrected spec",correctionInverse.literals,1);
  const runtime=input.expected.runtime,H=pool[runtime.controller].body,S=JSON.parse(pool[runtime.spec].body);
  const W=pool[runtime.workflow].body,ACT=JSON.parse(pool[runtime.activation].body);
  const BH=pool[I.baseline.controller].body,BS=JSON.parse(pool[I.baseline.spec].body);
  const PH=pool[I.producer.controller].body,PS=JSON.parse(pool[I.producer.spec].body);
  const N=pool[input.expected.native_controller].body,NS=JSON.parse(pool[input.expected.native_scope].body);
  const NT=JSON.parse(pool[input.expected.native_binding].body),T=pool[input.expected.transport].body;
  const pairs=new Map(C.pairs.map(p=>[p.path,p]));
  const selected=I.selected.map(r=>pairs.has(r.path)?{...r,body_ref:pairs.get(r.path).after_ref,record:pairs.get(r.path).after_record}:r);
  equal("final complete runtime source map",selected,F.source_map);
  equal("selected runtime file count",selected.length,15);
  for(const r of selected)equal("selected complete source "+r.path,identity(pool[r.body_ref].body),record(r.record));
  equal("final controller",F.selected.controller.computed_git_blob,runtime.controller);
  equal("final spec",F.selected.spec.computed_git_blob,runtime.spec);
  equal("final workflow",F.selected.workflow.computed_git_blob,runtime.workflow);
  equal("final inactive",F.selected.inactive_activation.computed_git_blob,runtime.activation);
  equal("contract uses final selected records",CT.selected,F.selected);
  equal("original selected body preserved",C.pairs[0].before_ref,I.runtime.controller);
  equal("sole controller correction span",C.pairs[0].stages.length,1);
  equal("sole schema-guard correction",pool[I.runtime.controller].body.replace(
    'cfg["schema"] == "p196-foundation-full93-host-original-component-bindings-export-v1"',
    'cfg["schema"] == "p196-foundation-full93-post-full34-recovery-host-original-component-bindings-export-v1"'),H);
  equal("spec literal across correction",I.runtime.spec,runtime.spec);
  for(const key of ["component","runtime","native_limits","native_group_caps","native_prior_debits","compact_preparation_limits","current_job_metadata"]){
    equal("unchanged baseline contract "+key,S[key],BS[key]);
  }
  for(const name of ["authenticate_retained_audit","read_nested_compact","component_binding","execute_component"]){
    equal("literal inherited method "+name,method(H,name),method(BH,name));
  }
  equal("literal native controller",S.component.controller.computed_git_blob,input.expected.native_controller);
  equal("literal native scope",S.component.scope.computed_git_blob,input.expected.native_scope);
  equal("literal native inactive",S.component.inactive_binding.computed_git_blob,input.expected.native_binding);
  equal("native scope counts",S.component.native_counts,NS.counts);
  for(const [hostKey,scopeKey]of [["runtime","runtime"],["native_limits","limits"],["native_group_caps","native_group_caps"],["native_prior_debits","prior_native_costs"],["compact_preparation_limits","preparation_limits"]]){
    equal("native control "+hostKey,S[hostKey],NS[scopeKey]);
  }
  equal("exact group cap",S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200});
  equal("no earlier native debit",S.native_prior_debits,{attempts:0,wall_seconds:0,cpu_seconds:0});
  equal("memory bound",S.native_limits.virtual_memory_bytes,8589934592);
  equal("audit wall bound",S.native_limits.per_audit_wall_seconds,60);
  equal("one Lean thread",S.native_limits.threads,1);
  equal("old aggregate resource ceilings", [S.native_limits.overall_wall_seconds,S.native_limits.overall_cpu_seconds],[1800,1800]);
  equal("native census",[NS.counts.fresh_modules,NS.counts.new_full_endpoints,NS.counts.explicit_arguments,NS.counts.native_stages,NS.counts.retained_parent_objects,NS.counts.retained_parent_context_files,NS.counts.initial_context_files,NS.counts.final_context_objects,NS.counts.final_context_files],[2,3,93,6,25,60,64,27,66]);
  equal("source closure11",S.source_files.length,11);
  for(const row of S.source_files){
    const r=selected.find(x=>x.path===row.path);check("closure member "+row.path,!!r);
    if(r)equal("closure byte pin "+row.path,record(r.record),record(row));
  }
  equal("source and audit order",NS.targets.map(t=>t.module),["P196.Direct196Nongrowth.FourNongrowingThirdSeventhObstruction","P196.Direct196Nongrowth.OlderThirdSecondProfileSeventhExclusion"]);
  equal("full imported interface arities",NS.targets.flatMap(t=>t.audit_example_arities),[24,25,44]);
  equal("native zero reruns/ledger", [NS.counts.accepted_dependency_compiles,NS.counts.accepted_dependency_replays,NS.counts.infrastructure_compiles,NS.counts.canonical_ledger_entries_added],[0,0,0,0]);
  const producerSource={};
  for(const row of PS.source_files)producerSource[row.path]=record(row);
  for(const [name,pathKey]of [["controller","controller_path"],["spec","spec_path"],["workflow","inactive_path"],["selector","companion_path"]]){
    producerSource[PS.workflow[pathKey]]=identity(pool[I.producer[name]].body);
  }
  equal("actual producer28 reconstructed source table",producerSource,S.producer.source_records);
  equal("current producer whole source count",Object.keys(producerSource).length,28);
  equal("producer workflow exact",S.producer.workflow_identity,PS.workflow);
  equal("producer native counts exact",S.producer.counts,PS.counts);
  for(const [name,pinKey]of [["controller","host"],["spec","spec"],["workflow","workflow"],["selector","selector"]]){
    equal("producer "+name+" selected identity",identity(pool[I.producer[name]].body),record(S.producer[pinKey]));
  }
  for(const alias of S.producer.accepted349_authority_aliases){
    equal("producer corrected alias "+alias.field,PS.accepted_next18_input[alias.field],alias.path);
    equal("producer alias closed "+alias.field,producerSource[alias.path],record(alias.record));
  }
  equal("both accepted349 aliases",S.producer.accepted349_authority_aliases.map(a=>a.field),["root_review_file","peer_review_file"]);
  const f=S.failed366,a=S.retained_audit,z=S.nested356;
  equal("failed366 source remains historical",f.source_commit,"704aed58f7515882ed5e4aaf40f57780d2729947");
  equal("failed366 exact archive",[f.artifact.id,f.artifact.bytes,f.artifact.sha256],[17972463584,7259174803,"2b5d3627f46e00ea2fde12d23f0e6026379c47013fecefb399ccee87bf3da4f9"]);
  equal("failed366 closure",[f.regular_files,f.primary_payload_files],[1872,1871]);
  equal("failed366 zero execution",[f.observed_component_started,f.observed_component_closed,f.native_wall_debit,f.native_cpu_debit],[false,false,0,0]);
  equal("audit362 exact archive",[a.artifact.id,a.artifact.bytes,a.artifact.sha256],[17971991313,6125726744,"1869f872aa8d415f77778a978007b48d21681c679eb10db2a64eab18864df1d2"]);
  equal("audit362 complete closure",[a.regular_files,a.payload_files],[413,412]);
  equal("356 exact archive",[z.artifact.id,z.artifact.bytes,z.artifact.sha256],[17969286790,5356322182,"d704058478c6534de4b121e0158fc533d6218eedd1dffeee92026ed98ccca7ce"]);
  equal("356 complete closure",[z.regular_files,z.payload_files],[1756,1755]);
  equal("producer retained366 identity",f.artifact,PS.parent.artifact);
  equal("producer retained362 identity",a.artifact,PS.retained_audit.artifact);
  equal("producer retained366 binding",record(f.primary_binding_record),record(PS.parent.primary_binding_record));
  equal("producer retained362 binding",record(a.binding_record),record(PS.retained_audit.primary_binding_record));
  equal("fixed local compact identity",[z.compact_record.bytes,z.compact_record.sha256,z.compact_record.computed_git_blob],[622486777,"5f130206584b02d846e1f8cba1adbcba82095bae6e1a15538a3f13d7b3d599a3","23b23a543042e4c1725fe5554f66bb1b58b9f63f"]);
  equal("literal route prefixes",[S.parent.output_prefix,f.output_prefix,a.output_prefix,z.output_prefix],["p196-a0-full34-recovery366-evidence/","p196-a0-full34-post-audit-evidence/","p196-original18-oldest-audit-retained356-evidence/","p196-original18-remaining3-retained352-evidence/"]);
  equal("literal outer/nested member paths",[S.paths.archive,S.producer.whole_current366_member,f.nested_audit_member,z.compact_member],["original/current-full34-recovery-primary.zip","original/current366-primary.zip","original/current-audit-primary.zip","retained/compact320.zip"]);
  for(const key of ["source_commit","base_commit","run_id","job_id","attempt","artifact_name","binding_record","regular_files","payload_files","root_custody_review_record","independent_custody_review_record","native_admission_record","outcome","native_attempt_record","native_acceptance_record"]){
    equal("future parent NULL "+key,S.parent[key],null);
  }
  equal("future artifact NULL",S.parent.artifact,{id:null,bytes:null,sha256:null});
  for(const [key,value]of Object.entries(S.future))equal("future current NULL "+key,value,null);
  for(const key of ["parent_artifact_id","base_commit","root_host_review","fresh_carrier_clearance"])equal("inactive current NULL "+key,ACT[key],null);
  equal("inactive state",ACT.state,"INACTIVE_SOURCE_ONLY");
  equal("activation final source pins",[ACT.controller_git_blob,ACT.spec_git_blob,ACT.workflow_git_blob],[runtime.controller,runtime.spec,runtime.workflow]);
  check("inactive host requires real binding",S.state!=="ROOT_BOUND_ONE_SUCCESSFUL_FULL34_RECOVERY_PRIMARY_FOR_FOUNDATION_FULL93");
  const pre=method(H,"source_preflight"),bound=method(H,"require_bound"),run=method(H,"run"),exec=method(H,"execute_component"),parent=method(H,"authenticate_parent"),failed=method(H,"authenticate_retained_failed366"),audit=method(H,"authenticate_retained_audit"),nested=method(H,"read_nested_compact"),collect=method(H,"collect"),exp=method(H,"export_original_component_bindings");
  ordered("preflight requires parent then source",pre,["require_bound(spec)","h.current_environment(spec)","activation,_,arec=read_json","for row in spec[\"source_files\"]","for which in (\"root_custody_review\",\"independent_custody_review\")","component=verified_module","scope,scope_raw=component.load_spec()"]);
  includes("preflight complete closure",pre,['require(len(records) == 16','ast.parse(own_raw.decode("utf-8")','ast.parse(body.decode("utf-8")','changed == {w["active_path"]:"A",w["activation_path"]:"M"}','["status","--porcelain=v1","--untracked-files=all"]','activation["base_commit"]+":"+path']);
  includes("mandatory future authority",bound,['complete_record(p[key],key)','p["regular_files"] == p["payload_files"]+1','"terminal_conclusion":"success"','"component_started":True,"component_closed":True','complete_record(p["native_attempt_record"]','complete_record(p["native_acceptance_record"]','p["native_admission_record"] is None','p["artifact"]["id"] not in old_ids']);
  ordered("single current intake before native",run,["require_bound(self.spec)","self.current_job(token)","path=self.acquire(token)","self.authenticate_parent(path)","self.execute_component()"]);
  equal("one acquire call",H.split("self.acquire(token)").length-1,1);
  equal("one job metadata call",H.split("self.current_job(token)").length-1,1);
  excludes("no acquisition override",H,["    def acquire(","    def response_parent(","    def current_job("]);
  includes("whole current authority joins",parent,['self.parent_binding_record','set(members)','self.stream_member','producer["source_records"]','current_binding','materialized_binding','producer["required_metadata"]','p["native_attempt_record"]','p["native_acceptance_record"]','self.failed366_authenticated and self.audit_authenticated']);
  ordered("parent success after nested authentication",parent,["self.authenticate_retained_failed366","self.parent_authenticated=True"]);
  includes("failed366 quarantine",failed,['p["primary_binding_record"]','p["regular_files"]','p["primary_payload_files"]','self.stream_member','"receipts/current-component-binding.json"','"receipts/materialized-component-binding.json"','"child/"','p["observed_failure"]','"native_wall_debit":0','"native_cpu_debit":0']);
  ordered("failed366 route close",failed,["self.authenticate_retained_audit","self.failed366_authenticated = True"]);
  includes("nested views no copied archive",parent,['with archive.open(members[prefix+whole],"r") as stream:','reader=h.TimedSeekReader','with zipfile.ZipFile(reader,"r") as retained:']);
  includes("audit original closure",audit,['self.stream_member','p["regular_files"]','p["payload_files"]','self.read_nested_compact','self.audit_authenticated=True']);
  includes("compact restored by exact authority",nested,['h.TimedSeekReader','zipfile.ZipFile','"EXACT25_PARENT_OBJECTS_AND_FULL60_CONTEXT_RESTORED"','self.compact_record','self.scope["admitted_parent"]']);
  excludes("no direct older archives materialized",H,["accepted349-primary.zip","derived/","extractall(","shutil.copyfile(","self.spec[\"failed366\"][\"artifact\"],\"download"]);
  ordered("native uses compact25 only",exec,["self.component_binding()","self.component.CompactInput(self.scope,binding)","prepared.authenticate().materialize_runtime()","self.component.FoundationFull93","gate.protected_inputs[str(outer)]","self.component_started=True","gate.run()"]);
  includes("whole current separately protected",exec,['outer=self.out/self.spec["paths"]["archive"]','self.g.file_record(outer,self.spec["parent"]["artifact"]["bytes"])','gate.protected_inputs[str(binding_path)]','gate.protected_inputs[str(materialized)]','self.gate.close_receipt(failure)','not self.gate.export_errors']);
  const cfg=S.host_binding_export;
  equal("corrected literal schema",cfg.schema,"p196-foundation-full93-post-full34-recovery-host-original-component-bindings-export-v1");
  includes("schema-consistent exporter",exp,['cfg["schema"] == "'+cfg.schema+'"','cfg["prefix"] == "FOUNDATION93_HOST_BINDING"','cfg["first_transfer_id"] == 8900000000','"native_raw_members_added": 0','"native_acceptance_claimed": False','"missing_originals_synthesized": 0']);
  equal("two separate bindings",cfg.members,["receipts/current-component-binding.json","receipts/materialized-component-binding.json"]);
  equal("binding bounded frame contract",[cfg.maximum_files,cfg.chunk_raw_bytes,cfg.chunk_base64_bytes,cfg.per_file_bytes,cfg.total_original_bytes,cfg.console_bytes,cfg.wall_seconds],[2,12288,16384,1048576,2097152,4194304,20]);
  ordered("raw exporter original bytes",exp,["record, raw = file_record","identity(raw) == record","emit(\"BEGIN\"","base64.b64encode(part)","emit(\"COMPLETE\"","new_json(out / cfg[\"receipt\"], report, out)"]);
  equal("native49 calculation",S.output_raw_contract.native_success_files,6*6+2*5+3);
  equal("separate original binding count",S.output_raw_contract.separate_host_binding_files,2);
  equal("exact six stage names",S.output_raw_contract.native_stage_names,["01-compile","02-replay","03-audit","04-compile","05-replay","06-audit"]);
  equal("native output markers",[S.output_raw_contract.acceptance_file,S.output_raw_contract.parent_validation_file,S.output_raw_contract.attempt_file],["foundation-full93-acceptance.json","foundation-full93-parent-validation.json","attempt-result.json"]);
  equal("no companion assumption",S.output_raw_contract.optional_companion,false);
  equal("bounded primary17 and collection22GiB",[S.limits.parent_max_archive_bytes,S.limits.parent_expanded_bytes,S.limits.collection_total_bytes],[17*1073741824,17*1073741824,22*1073741824]);
  equal("bounded virtual views",[S.limits.failed366_expanded_bytes,S.limits.audit_expanded_bytes,S.limits.nested_expanded_bytes],[12*1073741824,12*1073741824,10*1073741824]);
  equal("compact and metadata caps",[S.limits.compact_zip_bytes,S.limits.selected_metadata_bytes,S.limits.collection_file_limit],[1610612736,16777216,8192]);
  equal("finite preparation/download/collection",[S.limits.prepare_wall_seconds,S.limits.download_wall_seconds,S.limits.collection_wall_seconds],[1800,900,600]);
  includes("collector preserves failures",collect,["export_original_component_bindings(spec,out)","os.rename(","fallback_upload_paths","unverified","binding","COMPLETE_OUTPUT_INVENTORY"]);
  includes("literal transport security",T,["class TimedSeekReader","def response_parent","def stream_member","def zip_members","def acquire","parent_archive_endpoint_requests","parent_storage_transfers"]);
  includes("workflow source before intake",W,[runtime.controller,runtime.spec,"foundation_full93_host.py preflight","foundation_full93_host.py run","foundation_full93_host.py collect","include-hidden-files: true","compression-level: 0","cancel-in-progress: false","ulimit -v 8388608"]);
  ordered("workflow ordering",W,["Verify immutable component","foundation_full93_host.py preflight","GH_TOKEN:","foundation_full93_host.py run","if: always()","foundation_full93_host.py collect","uses: actions/upload-artifact@v4"]);
  equal("workflow own branch",S.branch,"research/serotine90-zero-gap-predecessor-20261224");
  includes("workflow isolated trigger",W,["      - "+S.branch,"      - "+S.workflow.active_path]);
  excludes("workflow no extra endpoints or runtime install",W,["curl ","wget ","elan ","workflow_dispatch:","create-release","compact_companion.py"]);
  check("exact primary-only three upload roots",W.includes("${{ runner.temp }}/"+S.paths.output_directory+"\n")&&W.includes("${{ runner.temp }}/"+S.paths.child_work_directory+"\n")&&W.includes("${{ runner.temp }}/"+S.paths.materialized_input_directory+"\n"));
  equal("all source native/provider operations unperformed",Object.fromEntries(["author496_reruns","author88_reruns","old_source_or_native_suites","python_or_lean_invocations","actual_or_synthetic_runtime_invocations","provider_archive_or_log_requests","ref_or_activation_actions"].map(k=>[k,input.qualification[k]])),{author496_reruns:0,author88_reruns:0,old_source_or_native_suites:0,python_or_lean_invocations:0,actual_or_synthetic_runtime_invocations:0,provider_archive_or_log_requests:0,ref_or_activation_actions:0});
  equal("source-only actual parent",input.qualification.actual_future_parent,null);
  equal("source-only actual current",input.qualification.current_execution,null);
  equal("source-only output/admission",[input.qualification.current_output,input.qualification.current_admission],[null,null]);
  equal("original author496 reference",A.source_gate.passed,496);
  equal("correction author88 reference",F.source_gate.passed,88);
  equal("correction gate not old rerun",F.source_gate.old496_rerun,false);
  const failedChecks=checks.filter(x=>!x.pass);
  return{schema:"p196-full93-post-full34-recovery-independent-source-checks-v1",
    status:failedChecks.length?"FAIL_SOURCE_CHECKS":"PASS_SOURCE_ONLY_CORRECTED_EXPORTER",
    passed:checks.length-failedChecks.length,failed:failedChecks.length,checks,
    selected:runtime,selected_author_index:input.expected.selected_author_index,
    source_pool_files:Object.keys(pool).length,runtime_files:15,
    original_inverse:oldInverse,export_correction_inverse:correctionInverse,
    source_only:true,current_execution:null,current_artifact:null,current_admission:null,
    unchanged_author496_reexecutions:0,unchanged_author88_reexecutions:0,
    actual_or_synthetic_runtime_invocations:0,provider_archive_log_requests:0,
    qualification:input.qualification};
}
