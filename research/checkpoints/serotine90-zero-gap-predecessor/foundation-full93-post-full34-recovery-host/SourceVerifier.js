"use strict";
/* Source-only differential gate. It never loads Python, opens an archive,
   executes Lean, or calls an actual-output verifier or decoder. */
function checkFull93RecoveryHostSource(I,U) {
  const checks=[];
  const canonical=x=>Array.isArray(x)?x.map(canonical):(x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x);
  const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
  const norm=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
  const ident=b=>U.rawIdentity(U.utf8Encode(b,U.LIMITS.logical_record_bytes));
  const check=(name,ok,detail)=>{checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});};
  const contains=(name,b,fragment)=>check(name,b.includes(fragment));
  const count=(s,x)=>s.split(x).length-1;
  const whole=id=>{const x=I.pool[id];if(!x||typeof x.body!=="string")throw Error("Missing complete source "+id);return x.body;};
  const method=(b,n)=>{const m=new RegExp("^    def "+n+"\\(","m").exec(b);if(!m)throw Error("Missing method "+n);const t=b.slice(m.index),e=/\n(?=    def |def |class |if __name__)/.exec(t);return e?t.slice(0,e.index):t;};
  const section=(b,n)=>{const m=new RegExp("^def "+n+"\\(","m").exec(b);if(!m)throw Error("Missing function "+n);const t=b.slice(m.index),e=/\n(?=def |class |if __name__)/.exec(t);return e?t.slice(0,e.index):t;};
  check("input schema",I.schema==="p196-foundation-full93-post-recovery-source-input-v1");
  check("source-only activity",eq(I.operations,{provider_archive_requests:0,original_log_requests:0,native_processes:0,actual_verifier_invocations:0,decoder_invocations:0,synthetic_current_fixtures:0,old_author_suites_rerun:0,ref_mutations:0}));
  check("Python syntax qualification",I.python_ast_executed===false&&I.python_ast_gate_is_runtime_pre_intake===true);
  for(const [id,p] of Object.entries(I.pool))check("complete body "+id,["utf8","utf-8"].includes(p.encoding)&&eq(ident(p.body),norm(p.record))&&id===norm(p.record).computed_git_blob);
  check("frozen historical baseline",I.baseline_index==="90c6e1d7043c07ffac9d0b382c2c3075e3cb2151");
  check("selected recovery producer index",I.producer_index==="0afd15aafda371681f50862356ceb5c71e8e0031");
  check("fifteen selected local runtime files",I.selected.length===15&&new Set(I.selected.map(r=>r.path)).size===15);
  for(const row of I.selected)check("selected identity "+row.path,eq(ident(whole(row.body_ref)),norm(row.record))&&row.body_ref===norm(row.record).computed_git_blob);
  const inv=I.inverse;
  check("complete inverse counts",eq(inv.counts,{pairs:15,changed_pairs:4,literal_pairs:11,stages:49,positions:49}));
  let stages=0,literals=0;
  for(const p of inv.pairs) {
    let b=whole(p.before_ref);
    check("pair before "+p.path,eq(ident(b),norm(p.before_record)));
    for(const s of p.stages) {
      check("stage before "+p.path+" #"+s.number,eq(ident(b),norm(s.before)));
      check("exact removed span "+p.path+" #"+s.number,b.slice(s.position,s.position+s.deleted.length)===s.deleted);
      b=b.slice(0,s.position)+s.inserted+b.slice(s.position+s.deleted.length);
      check("stage after "+p.path+" #"+s.number,eq(ident(b),norm(s.after)));
      stages++;
    }
    check("forward complete pair "+p.path,b===whole(p.after_ref)&&eq(ident(b),norm(p.after_record)));
    for(const s of [...p.stages].reverse()) {
      check("reverse inserted span "+p.path+" #"+s.number,b.slice(s.position,s.position+s.inserted.length)===s.inserted);
      b=b.slice(0,s.position)+s.deleted+b.slice(s.position+s.inserted.length);
    }
    check("reverse complete pair "+p.path,b===whole(p.before_ref));
    if(!p.stages.length){literals++;check("literal unchanged pair "+p.path,p.before_ref===p.after_ref);}
    const row=I.selected.find(r=>r.path===p.path);
    check("inverse selected join "+p.path,!!row&&row.body_ref===p.after_ref&&eq(norm(row.record),norm(p.after_record)));
  }
  check("actual stage and literal totals",stages===49&&literals===11);
  const C=whole(I.runtime.controller),S=JSON.parse(whole(I.runtime.spec)),W=whole(I.runtime.workflow),A=JSON.parse(whole(I.runtime.activation));
  const BC=whole(I.baseline.controller),BS=JSON.parse(whole(I.baseline.spec));
  const P=whole(I.producer.controller),PS=JSON.parse(whole(I.producer.spec)),PW=whole(I.producer.workflow);
  const FPS=JSON.parse(whole(S.failed366_producer.spec.computed_git_blob));
  const FP=whole(S.failed366_producer.host.computed_git_blob);
  const AP=whole(S.audit_producer.host.computed_git_blob);
  const nativeScope=JSON.parse(whole(S.component.scope.computed_git_blob));
  const cfg=S.component;
  const directory="research/checkpoints/serotine90-zero-gap-predecessor/foundation-full93-post-full34-recovery-host";
  check("selected directory",I.directory===directory&&S.workflow.packet_directory===directory);
  check("scope inactive",S.state==="INACTIVE_FUTURE_SUCCESSFUL_FULL34_RECOVERY_PRIMARY_UNBOUND");
  check("all current execution placeholders NULL",Object.values(S.future).every(x=>x===null));
  for(const key of ["source_commit","base_commit","run_id","job_id","attempt","artifact_name","binding_record","regular_files","payload_files","root_custody_review_record","independent_custody_review_record","native_admission_record","outcome","native_attempt_record","native_acceptance_record"])
    check("future parent NULL "+key,S.parent[key]===null);
  check("future parent artifact NULL",eq(S.parent.artifact,{id:null,bytes:null,sha256:null}));
  check("inactive activation",A.state==="INACTIVE_SOURCE_ONLY"&&["parent_artifact_id","base_commit","root_host_review","fresh_carrier_clearance"].every(k=>A[k]===null));
  check("dependent activation pins",A.controller_git_blob===I.runtime.controller&&A.spec_git_blob===I.runtime.spec&&A.workflow_git_blob===I.runtime.workflow);
  check("controller specification pin",count(C,'SPEC_GIT = "'+I.runtime.spec+'"')===1);
  check("workflow controller and spec pins",W.includes(I.runtime.controller)&&W.includes(I.runtime.spec));
  check("workflow activation namespace",A.workflow_path===S.workflow.active_path&&W.includes(S.workflow.active_path)&&A.workflow_name===S.workflow.name);
  check("literal component selection",eq(S.component,BS.component));
  for(const key of ["runtime","native_limits","native_group_caps","native_prior_debits","compact_preparation_limits","producer_native","audit_producer","audit_producer_native","retained_audit","nested356"])
    check("unchanged fixed authority "+key,eq(S[key],BS[key]));
  check("same prior0 and native1200",eq(S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&eq(S.native_prior_debits,{attempts:0,wall_seconds:0,cpu_seconds:0}));
  check("native resource settings",S.native_limits.overall_wall_seconds===1800&&S.native_limits.overall_cpu_seconds===1800&&S.native_limits.virtual_memory_bytes===8589934592&&S.native_limits.per_audit_wall_seconds===60&&S.native_limits.threads===1);
  check("component exact source/scope/template",cfg.controller.computed_git_blob==="a02502cb75274abeedab9f8bde82592fed8675a0"&&cfg.scope.computed_git_blob==="7e1852c933a6c9db6e76d712cbcadd9e88443432"&&cfg.inactive_binding.computed_git_blob==="b7835502248a22725001c504a094659da27df04d");
  check("full93 literal counts",eq(nativeScope.counts,cfg.native_counts)&&nativeScope.counts.fresh_modules===2&&nativeScope.counts.new_full_endpoints===3&&nativeScope.counts.explicit_arguments===93&&nativeScope.counts.native_stages===6);
  check("full24 precedes full69",eq(nativeScope.targets.map(r=>r.module),["P196.Direct196Nongrowth.FourNongrowingThirdSeventhObstruction","P196.Direct196Nongrowth.OlderThirdSecondProfileSeventhExclusion"]));
  check("native strict contexts",nativeScope.counts.retained_parent_objects===25&&nativeScope.counts.retained_parent_context_files===60&&nativeScope.counts.initial_context_files===64&&nativeScope.counts.final_context_objects===27&&nativeScope.counts.final_context_files===66);
  check("only added custody count",eq(S.counts,{...BS.counts,whole366_archive_copies:0}));
  check("only added bounded view limits",eq(S.limits,{...BS.limits,failed366_zip_entries:8192,failed366_expanded_bytes:12884901888}));
  check("finite physical envelopes unchanged",S.limits.parent_max_archive_bytes===18253611008&&S.limits.parent_expanded_bytes===18253611008&&S.limits.collection_total_bytes===23622320128&&S.limits.compact_zip_bytes===1610612736);
  check("eleven runtime dependencies",S.source_files.length===11);
  for(const row of S.source_files){const selected=I.selected.find(r=>r.path===row.path);check("runtime source selection "+row.path,!!selected&&eq(norm(selected.record),norm(row)));}
  check("descriptive transport path now exact",S.transport.path===directory+"/helpers/custody_transport.py"&&S.source_files.some(r=>r.path===S.transport.path&&eq(norm(r),norm(S.transport))));
  check("transport bytes unchanged",norm(S.transport).computed_git_blob==="cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5"&&eq(norm(S.transport),norm(BS.transport)));
  for(const name of ["authenticate_retained_audit","read_nested_compact","component_binding","execute_component","run"])
    check("literal inherited method "+name,method(C,name)===method(BC,name));
  check("same helper imports",contains!==null&&C.includes('HERE/"helpers/custody_transport.py"'));
  check("exact new producer pins",S.producer.host.computed_git_blob===I.producer.controller&&S.producer.spec.computed_git_blob===I.producer.spec&&S.producer.workflow.computed_git_blob===I.producer.workflow&&S.producer.selector.computed_git_blob===I.producer.selector);
  const producerRows=Object.fromEntries(PS.source_files.map(r=>[r.path,norm(r)]));
  producerRows[PS.workflow.controller_path]=norm(I.pool[I.producer.controller].record);
  producerRows[PS.workflow.spec_path]=norm(I.pool[I.producer.spec].record);
  producerRows[PS.workflow.inactive_path]=norm(I.pool[I.producer.workflow].record);
  producerRows[PS.workflow.companion_path]=norm(I.pool[I.producer.selector].record);
  check("complete producer28 table from literal spec",Object.keys(producerRows).length===28&&eq(producerRows,S.producer.source_records));
  check("literal producer workflow and native scope",eq(S.producer.workflow_identity,PS.workflow)&&eq(S.producer.counts,PS.counts)&&eq(S.producer.native_scope,PS.component.unchanged_scope));
  check("producer collector identity",P.includes('"schema":"'+S.producer.binding_schema+'"')&&P.includes('"schema":"'+S.producer.result_schema+'"')&&P.includes('"'+S.producer.source_schema+'"'));
  check("producer fixed members",S.producer.whole_current366_member===PS.paths.archive&&S.producer.compact_member===PS.paths.compact_archive&&S.parent.output_prefix===PS.paths.output_directory+"/");
  check("retained failed366 record copied literally",eq(Object.fromEntries(Object.entries(S.failed366).filter(([k])=>k!=="route_role")),PS.parent));
  check("failed366 source authority literal",eq(S.failed366_source_authority,PS.failed366_producer_reference));
  check("failed366 original producer literal",eq(S.failed366_producer,BS.producer));
  check("failed366 lineage fixed fields",eq(S.failed366_binding_expected,{historical_compact320_artifact:PS.compact_parent.artifact,accepted_next18_carrier:PS.accepted_next18.carrier,accepted_next18_nested_original_members:FPS.derived_archive.original_members,retained352_carrier:PS.retained352.artifact}));
  check("two accepted349 alias rows",S.producer.accepted349_authority_aliases.length===2&&eq(S.producer.accepted349_authority_aliases.map(r=>r.field),["root_review_file","peer_review_file"]));
  for(const alias of S.producer.accepted349_authority_aliases)check("producer alias join "+alias.field,alias.path===PS.accepted_next18_input[alias.field]&&eq(alias.record,S.producer.source_records[alias.path]));
  check("only fixed historical failure has zero native debit",S.failed366.terminal_outcome==="FAILURE"&&S.failed366.observed_component_started===false&&S.failed366.observed_component_closed===false&&S.failed366.native_wall_debit===0&&S.failed366.native_cpu_debit===0);
  const bound=section(C,"require_bound"),pre=section(C,"source_preflight");
  contains("success-only parent guard",bound,'"terminal_conclusion":"success"');
  contains("closed successful parent outcome",bound,'outcome == {"terminal_conclusion":"success"');
  contains("both parent original records mandatory",bound,'complete_record(p["native_acceptance_record"],"parent native acceptance")');
  contains("parent attempt mandatory",bound,'complete_record(p["native_attempt_record"],"parent native attempt")');
  contains("no imported parent proof",bound,'p["native_admission_record"] is None');
  contains("historical366 endpoint excluded",bound,'old_ids={spec["failed366"]["artifact"]["id"]');
  contains("activation before environment",pre,'require_bound(spec)');
  check("preflight order",pre.indexOf("require_bound(spec)")<pre.indexOf("h.current_environment(spec)"));
  contains("complete source gate before metadata",W,'foundation_full93_host.py preflight');
  check("workflow preflight before run",W.indexOf("foundation_full93_host.py preflight")<W.indexOf("foundation_full93_host.py run"));
  contains("Python AST planned before intake",pre,'ast.parse(own_raw.decode("utf-8")');
  contains("clean base two-path gate",pre,'len(delta) == 5');
  contains("future custody review byte authentication",pre,'expected_record(record,spec["parent"][which+"_record"]');
  contains("fixed source map size16",pre,'len(records) == 16');
  const outer=method(C,"authenticate_parent"),failed=method(C,"authenticate_retained_failed366");
  for(const [label,fragment] of [
    ["whole outer byte gate",'self.archive_record["sha256"] == p["artifact"]["sha256"]'],
    ["complete outer member bijection",'set(members) == {prefix+name for name in files}|{bname}'],
    ["whole outer expansion",'expanded == sum(info.file_size for info in members.values())'],
    ["all outer payloads authenticated",'self.stream_member(archive,members[prefix+name],files[name],destination)'],
    ["source28 exact set",'{name for name in files if name.startswith("source/")} == set(source_names)'],
    ["bounded source/control selection",'<= lim["selected_metadata_bytes"]'],
    ["original component bindings",'current_binding,current_raw=original("receipts/current-component-binding.json")'],
    ["three-only materialization",'if key not in producer["materialized_binding_fields"]'],
    ["current original attempt", 'attempt["native_group_caps"] == producer["native_group_caps"]'],
    ["current original acceptance",'acceptance["fresh_explicit_arguments"] == 34'],
    ["separate current366 validation",'validation["schema"] == "p196-full34-current366-primary-authentication-v1"'],
    ["separate audit362 validation",'audit_validation["schema"] == "p196-full34-post-audit-primary-authentication-v1"'],
    ["local nested366 view",'self.authenticate_retained_failed366(retained,files[whole])'],
    ["both nested authorities complete",'self.failed366_authenticated and self.audit_authenticated'],
    ["same compact cross-route",'expected_record(self.compact_record,files[compact]'],
    ["no absent native success invented",'require(name not in files and binding[pointer] is None']
  ])contains(label,outer,fragment);
  check("three original materialization fields literal",eq(S.producer.materialized_binding_fields,["input_root","runtime_root","whole_current_carrier_custody"]));
  for(const key of ["whole_current366_verified","whole_current366_member","current366_parent_artifact","retained_audit_carrier","retained_audit_member_in_current366","observed_current366_validation","observed_audit_validation","observed_original_component_bindings_export"])
    check("current collector key emitted "+key,P.includes('"'+key+'":')&&outer.includes('binding["'+key+'"]'));
  for(const key of ["whole_current366_record","current366_complete_byte_authority_validated","original_failed366_outcome","virtual_audit_record","virtual_audit_binding_record"])
    check("current result key emitted "+key,P.includes('"'+key+'":')&&outer.includes('result["'+key+'"]'));
  for(const [label,fragment] of [
    ["retained archive whole identity",'{k:whole_record[k] for k in ("bytes","sha256")}'],
    ["retained inventory exact1872",'len(members) == p["regular_files"] == p["primary_payload_files"]+1'],
    ["fixed retained binding",'self.read_member(archive,members[binding_name],p["primary_binding_record"])'],
    ["retained complete names",'set(members) == {prefix+name for name in files}|{binding_name}'],
    ["retained complete sizes",'all(members[prefix+name].file_size == record["bytes"]'],
    ["retained source26",'len(source_names) == 26'],
    ["retained all payload hash",'self.stream_member(archive,members[prefix+name],files[name],destination)'],
    ["retained no native outputs",'not any(name.startswith(("child/","input/")) for name in files)'],
    ["retained absent original bindings",'"receipts/current-component-binding.json","receipts/materialized-component-binding.json"'],
    ["retained exact failure",'result["failure"] == p["observed_failure"]'],
    ["retained Root authority",'source["root_host_review"] == authority["root_source_review"]["computed_git_blob"]'],
    ["retained original activation",'projected(source["activation_record"]),projected(authority["activation"])'],
    ["retained empty binding export",'exported == p["binding_export_report"] and exported["files"] == {}'],
    ["retained complete historical snapshot",'{name for name in files if name.startswith(p["historical_snapshot_prefix"])} == set(expected_snapshot)'],
    ["nested362 only a view",'self.authenticate_retained_audit(retained,files[whole])'],
    ["retained validation durable",'self.out/"receipts/retained-failed366-validation.json"'],
    ["historical native debit0",'"native_stages":0,"native_wall_debit":0,"native_cpu_debit":0'],
    ["no copies claim",'"whole366_disk_copies":0,"whole_audit_disk_copies":0,"whole356_disk_copies":0']
  ])contains(label,failed,fragment);
  check("no nested archive extraction or native calls",!/(extractall|extract\(|subprocess|Popen|urlopen|requests\.|gate\.run\(|materialize_runtime\()/m.test(failed));
  contains("view finite deadline",failed,'h.TimedSeekReader(stream,files[whole]["bytes"],self.remaining)');
  contains("original partial failure unchanged",FP,'self.accepted_input_record');
  contains("known old audit producer exists",AP,'"p196-original18-oldest-audit-retained356');
  const ex=method(C,"execute_component");
  contains("literal CompactInput used",ex,'prepared=self.component.CompactInput(self.scope,binding)');
  contains("native parent same compact",ex,'prepared.authenticate().materialize_runtime()');
  contains("current outer protected through native",ex,'gate.protected_inputs[str(outer)]=protected');
  contains("source protected through native",ex,'gate.protected_inputs[str(path)]=protected');
  contains("same native controller invoked",ex,'self.component.FoundationFull93(self.scope,self.scope_raw,active,active_raw,prepared)');
  contains("close all started native scopes",ex,'self.gate.close_receipt(failure)');
  const collect=section(C,"collect");
  for(const term of ['"whole366_disk_copies":0','"whole_audit_disk_copies":0','"whole356_disk_copies":0','"older352_349_extractions":0','"optional_companion_selected":False','"native_acceptance_claimed_by_collector":False'])
    contains("collector qualification "+term,collect,term);
  contains("collector exact whole current",collect,'record["sha256"] == art["sha256"]');
  contains("collector durable partial bytes",collect,'"UNVERIFIED_DIAGNOSTIC_BYTES"');
  contains("collector finite bytes",collect,'total <= spec["limits"]["collection_total_bytes"]');
  check("unchanged binding byte protocol",eq(Object.fromEntries(Object.entries(S.host_binding_export).filter(([k])=>k!=="schema")),Object.fromEntries(Object.entries(BS.host_binding_export).filter(([k])=>k!=="schema"))));
  check("native49+2 contract",S.output_raw_contract.native_success_files===49&&S.output_raw_contract.separate_host_binding_files===2&&S.output_raw_contract.compiler_observations===2&&eq(S.output_raw_contract.native_stage_names,["01-compile","02-replay","03-audit","04-compile","05-replay","06-audit"]));
  check("failure keeps genuine prefix only",S.output_raw_contract.complete_prefix_preserved_on_failure===true&&S.output_raw_contract.partial_objects_are_not_acceptance===true);
  check("binding export does not add native files",S.host_binding_export.native_raw_members_added===0&&S.host_binding_export.missing_originals_synthesized===0&&S.host_binding_export.original_bytes_rewritten===0);
  check("binding chunk and time caps",S.host_binding_export.first_transfer_id===8900000000&&S.host_binding_export.maximum_files===2&&S.host_binding_export.chunk_raw_bytes===12288&&S.host_binding_export.chunk_base64_bytes===16384&&S.host_binding_export.wall_seconds===20);
  check("read-only workflow permissions",W.includes("contents: read")&&W.includes("actions: read")&&!W.includes(": write"));
  check("90-minute host and8GiB",W.includes("timeout-minutes: 90")&&W.includes("ulimit -v 8388608"));
  check("preservation always runs",count(W,"if: always()")===2&&W.includes("include-hidden-files: true")&&W.includes("compression-level: 0"));
  check("primary only upload",count(W,"actions/upload-artifact@v4")===1&&!W.includes("compact_companion.py"));
  check("new host route only",!W.includes("/foundation-full93-post-full34-host/")&&W.includes("/foundation-full93-post-full34-recovery-host/"));
  const failedChecks=checks.filter(x=>!x.pass);
  return {schema:"p196-foundation-full93-post-recovery-source-checks-v1",status:failedChecks.length?"SOURCE_CHECK_FAILURE":"PASS_SOURCE_ONLY_PARAMETERIZED_FUTURE_RECOVERY_HOST",
    checks:checks.length,passed:checks.length-failedChecks.length,failed:failedChecks.length,results:checks,
    selected_runtime:I.runtime,inverse_counts:inv.counts,current_future_bindings:null,
    native_scope:{modules:2,endpoints:3,arguments:93,stages:6,parent_objects:25,parent_files:60,initial_files:64,final_objects:27,final_files:66},
    source_only:true,python_ast_executed:false,python_ast_required_before_provider:true,
    source_authorship:I.authorship,operations:I.operations};
}
