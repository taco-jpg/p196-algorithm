function verifyOldestAuditActualControlSource(I,U){
  const checks=[];
  const check=(condition,label)=>{if(!condition)throw Error(label);checks.push(label);};
  const id=raw=>U.rawIdentity(U.utf8Encode(raw,U.LIMITS.logical_record_bytes));
  const same=(a,b)=>U.equalLosslessValues(a,b);
  const auth=(body,label)=>{check(body&&typeof body.raw==="string",label+" complete source");U.assertIdentity(id(body.raw),body.record,label);checks.push(label+" exact bytes");return body.raw;};
  const has=(body,token,label)=>check(body.includes(token),label);
  check(I.schema==="p196-oldest-audit-actual-control-complete-source-input-v1","Complete source input schema");
  auth(I.utility,"Literal byte utility");
  check(I.utility.record.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa","Existing byte utility pinned");
  check(Object.keys(I.selected).length===7&&Object.keys(I.producers).length===11,"Seven selected controls and eleven complete producer bodies");
  for(const [key,value]of Object.entries(I.selected))auth(value,"Selected "+key);
  for(const [key,value]of Object.entries(I.producers))auth(value,"Producer "+key);
  auth(I.inverse,"Whole source inverse");
  const s=I.selected,p=I.producers,V=s.verifier.raw,D=s.binding_decoder.raw,N=s.native_decoder.raw;
  const contract=JSON.parse(s.contract.raw),spec=JSON.parse(p.spec.raw),scope=JSON.parse(p.scope.raw);
  const output=JSON.parse(p.output_contract.raw),inverse=JSON.parse(I.inverse.raw);
  check(inverse.schema==="p196-oldest-audit-actual-host-control-complete-source-inverse-v1","Exact inverse schema");
  check(inverse.counts.pairs===7&&inverse.counts.stages===38&&inverse.counts.positions===41,"Seven complete pairs,38 stages,41 positioned replacements");
  let stageCount=0,positionCount=0;
  const afterByName={};
  for(const pair of inverse.pairs){
    auth(pair.before,"Before "+pair.path);auth(pair.after,"After "+pair.path);
    let current=pair.before.raw;
    for(const stage of pair.stages){
      U.assertIdentity(id(current),stage.before,"stage before "+stage.label);
      check(stage.offset_units==="UTF16_CODE_UNITS"&&Array.isArray(stage.positions)&&stage.positions.length>0,
            "Explicit positions "+stage.label);
      const positions=stage.positions;
      check(positions.every((v,j)=>Number.isSafeInteger(v)&&v>=0&&(j===0||v>=positions[j-1]+stage.old.length)),
            "Ordered nonoverlapping positions "+stage.label);
      for(let j=positions.length-1;j>=0;j--){
        const at=positions[j];
        if(current.slice(at,at+stage.old.length)!==stage.old)throw Error("Wrong exact old span "+stage.label);
        current=current.slice(0,at)+stage.new+current.slice(at+stage.old.length);
      }
      U.assertIdentity(id(current),stage.after,"stage after "+stage.label);
      stageCount++;positionCount+=positions.length;
    }
    check(current===pair.after.raw,"Complete forward source "+pair.path);
    for(let k=pair.stages.length-1;k>=0;k--){
      const stage=pair.stages[k];
      U.assertIdentity(id(current),stage.after,"reverse before "+stage.label);
      for(let j=stage.positions.length-1;j>=0;j--){
        const at=stage.positions[j]+j*(stage.new.length-stage.old.length);
        if(current.slice(at,at+stage.new.length)!==stage.new)throw Error("Wrong exact new span "+stage.label);
        current=current.slice(0,at)+stage.old+current.slice(at+stage.new.length);
      }
      U.assertIdentity(id(current),stage.before,"reverse after "+stage.label);
    }
    check(current===pair.before.raw,"Complete reverse source "+pair.path);
    const name=pair.path.split("/").at(-1);check(!afterByName[name],"Unique inverse path "+name);afterByName[name]=pair.after;
    if(pair.kind==="LITERAL_SUPPLIER_COPY")check(pair.stages.length===0&&pair.before.raw===pair.after.raw,"Literal supplier body "+name);
  }
  check(stageCount===38&&positionCount===41,"Actual full inverse counts");
  const names={verifier:"ActualHostVerifier.js",binding_decoder:"BindingDecoder.js",template:"ActualInputTemplate.json",
    decoder_template:"BindingDecoderInputTemplate.json",native_decoder:"NativeRawDecoder.js",
    native_decoder_template:"NativeDecoderInputTemplate.json",contract:"Contract.json"};
  for(const [key,name]of Object.entries(names))check(afterByName[name].raw===s[key].raw,"Selected body equals inverse after "+key);
  check(typeof new Function(V+";return verifyOldestAuditActualHostBoundary;")()==="function","Actual host verifier syntax constructs without invocation");
  check(typeof new Function(D+";return decodeOldestAuditHostBindingOriginals;")()==="function","Binding decoder syntax constructs without invocation");
  check(typeof new Function(N+";return decodeOriginal18NativeRaw;")()==="function","Literal native decoder syntax constructs without invocation");
  const pins={host:"0308853b93a74551021aabdc33bf173dd85cb0d0",spec:"a9e8247264858468b771513e954f2660f15f9950",
    workflow:"ab957a79f2c8fa41c0e1120b3038a88ebb4c1386",inactive:"cfdd0bfe47216052af17dad63d756ce65654ef7c",
    component:"6d494e5b926c8b71a9022448b24c38aebcb952fa",scope:"164b834247ad4e7163eb16ce0d80c6c763670dd0",
    native_inactive:"0bcdccbe7d0fe8f9b7ea979effc433fe29259e70",exporter:"690777b2d99c3ea6284581dbe5f4f1c423d58e91",
    output_contract:"659989b019d3f83d95c15a80df3fe0717bab61da",host_author_index:"a5c462e90a8976cac45063b2e3d4a943bdbe6e98"};
  for(const [key,pin]of Object.entries(pins))check(p[key].record.computed_git_blob===pin,"Exact frozen producer "+key);
  for(const key of ["host","spec","workflow","inactive"])has(V,p[key].record.computed_git_blob,"Actual verifier binds reviewed "+key);
  check(s.native_decoder.record.computed_git_blob==="f0b23dd08e96aaad9b3dd705396340ac211bfee1","Generic native decoder unchanged");
  check(spec.parent.artifact.id===17969286790&&spec.parent.artifact.bytes===5356322182,"Exact genuine current356 parent metadata");
  check(spec.parent.artifact.sha256==="d704058478c6534de4b121e0158fc533d6218eedd1dffeee92026ed98ccca7ce","Whole original356 SHA retained");
  check(spec.parent.root_admission_record.computed_git_blob==="86b414d686f7201720f2277c8a6e2da1998b8ef0"&&
    spec.parent.independent_review_record.computed_git_blob==="7714a8420c5842cbae920e18a913a8d61069045b","Genuine partial-prefix Root and peer retained");
  check(same(contract.fixed_parent.artifact,spec.parent.artifact),"Contract current parent identity literal");
  check(same(spec.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&same(scope.native_group_caps,spec.native_group_caps),"Native cumulative1200 caps unchanged");
  check(same(spec.native_prior_debits,{wall_seconds:1000,cpu_seconds:894})&&same(scope.prior_native_costs,spec.native_prior_debits),"Exact prior1000wall894CPU charges unchanged");
  for(const [key,value]of Object.entries({source_compiles:0,object_replays:0,full_audits:1,full_endpoints:1,explicit_arguments:18,native_stages:1,compiler_observations:2}))
    check(spec.counts[key]===value,"Frozen audit-only count "+key);
  check(spec.counts.original_context_objects===34&&spec.counts.original_context_files===89&&spec.counts.original_native_files===64&&spec.counts.input_files===156,"Direct original34/89,64 originals,156 inputs");
  check(spec.output_raw_contract.native_success_files===19&&spec.output_raw_contract.separate_host_binding_files===2&&spec.output_raw_contract.optional_companion===false,"Nineteen native plus two bindings and no companion");
  const wanted=["attempt-result.json","compiler-after-native.json","compiler-before-native.json","oldest-audit-resume-acceptance.json","oldest-audit-resume-parent-validation.json",
    "stage-inputs/01-audit.json","stage-results/01-audit.json","stages/01-audit/process-result.json","stages/01-audit/started.json","stages/01-audit/stderr.bin","stages/01-audit/stdout.bin",
    "stages/compiler-after-native/process-result.json","stages/compiler-after-native/started.json","stages/compiler-after-native/stderr.bin","stages/compiler-after-native/stdout.bin",
    "stages/compiler-before-native/process-result.json","stages/compiler-before-native/started.json","stages/compiler-before-native/stderr.bin","stages/compiler-before-native/stdout.bin"].sort();
  check(wanted.length===19&&new Set(wanted).size===19,"Explicit complete native19 set");
  check(output.success_raw_file_count===19&&same(output.success_raw_members.slice().sort(),wanted),"Native output contract literal success19");
  check(same(I.expected.native_success_members.slice().sort(),wanted)&&same(contract.native_stream.success_members.slice().sort(),wanted),"Complete source fixture and contract agree with producer");
  const extracted=/const expectedNativeMembers=(\[[^\n]*\]);/.exec(V);
  check(extracted&&same(JSON.parse(extracted[1]).sort(),wanted),"Actual verifier exact19 member allowlist");
  for(const token of ['this.expectedNames','native31_members_added===0'])check(!V.includes(token),"No obsolete host field "+token);
  has(V,'native.files.length<=19&&(e.terminal_outcome!=="SUCCESS"||native.files.length===19)',"Complete native19 required only for observed success");
  has(V,'native.errors.length===0&&native.missing_members.length===0&&native.incomplete_transfers.length===0',"Incomplete native transport cannot pass");
  has(V,'native_admission:false',"Outer host control grants no native acceptance");
  has(V,'native_acceptance===false',"Collector marker cannot grant native acceptance");
  has(V,'bindings.status==="BOTH_ORIGINAL_BINDINGS_COMPLETE"&&bindings.files.length===2',"Both separate original bindings required");
  has(V,'U.assertIdentity(U.rawIdentity(U.utf8Encode(f.body)),norm(f.record),member)',"Both complete original binding bodies byte authenticated");
  has(V,'v.parent_authority_status==="ROOT_AND_PEER_VALIDATED_TWO_PREFIX_MODULES_AND_OLDEST_COMPILE_REPLAY_AUDIT_PENDING"',"Failed prior batch qualification retained");
  has(V,'norm(v.parent_root_admission_record),norm(spec.parent.root_admission_record)',"Actual binding Root356 authority joined");
  has(V,'norm(v.parent_independent_review_record),norm(spec.parent.independent_review_record)',"Actual binding independent356 authority joined");
  has(V,'norm(v.controller_record),norm(spec.component.controller)',"Actual component controller joined");
  has(V,'norm(v.scope_record),norm(spec.component.scope)',"Actual component scope joined");
  has(V,'v.provider_requests_by_component===0&&v.accepted_native_reruns===0',"No accepted native rerun and no component provider");
  has(V,'bindings.files.find(f=>f.member===expected[0]).body===bindings.files.find(f=>f.member===expected[1]).body',"Direct-root two original binding bytes identical");
  has(p.host.raw,'new_bytes(self.out/"receipts/materialized-component-binding.json",raw,self.out,readonly=True)',"Producer writes identical materialized raw original");
  has(p.host.raw,'new_bytes(root_path,raw,self.out,readonly=True)',"Producer writes same current raw original");
  has(V,'v.workflow_name===spec.workflow.name&&v.job_name===spec.workflow.job_key',"Native binding uses workflow job key");
  has(V,'job.workflow_name===spec.workflow.name&&job.name===spec.workflow.job_name',"Terminal metadata uses displayed job name");
  has(p.host.raw,'workflow_name=self.spec["workflow"]["name"],job_name=self.spec["workflow"]["job_key"]',"Producer exact job-key binding");
  const cfg=spec.host_binding_export;
  check(cfg.prefix==="OLDEST_AUDIT_HOST_BINDING"&&cfg.first_transfer_id===8800000000,"Disjoint original-binding namespace and transfer range");
  check(cfg.schema==="p196-oldest-audit-host-original-component-bindings-export-v1","Exact producer binding schema");
  check(cfg.per_file_bytes===1048576&&cfg.total_original_bytes===2097152&&cfg.console_bytes===4194304&&cfg.maximum_files===2&&cfg.wall_seconds===20,"Fixed bounded original-binding export");
  check(cfg.chunk_raw_bytes===12288&&cfg.chunk_base64_bytes===16384,"Fixed12KiB raw and16KiB encoded chunks");
  check(same(cfg.members,["receipts/current-component-binding.json","receipts/materialized-component-binding.json"]),"Exact two producer original paths");
  for(const token of [cfg.schema,cfg.prefix,"8800000000","1048576","2097152","4194304","12288","16384"])
    has(D,token,"Binding decoder exact producer token "+token);
  has(D,'frameCount<=180',"Finite binding frame count");
  has(D,'U.assertIdentity(U.rawIdentity(logBytes),normalize(expected.log_record)',"Whole original LOG authenticated before decoding");
  has(D,'original.replace(/^\\uFEFF/,"")',"Only parsed timestamp-prefix BOM is removed");
  has(D,'v.run_id===String(expected.run_id)&&v.attempt===String(expected.attempt)',"Producer environment-string run and attempt retained");
  has(D,'equal(header,t.begin)',"COMPLETE header equals genuine BEGIN");
  has(D,'U.assertIdentity(record,normalize(t.begin.record),t.begin.member)',"Complete assembled binding identity checked");
  has(D,'U.parseLosslessJSON(body)',"Original binding JSON parsed losslessly without rewriting raw bytes");
  has(D,'report.native_raw_members_added===0',"Decoder uses genuine current native_raw_members_added field");
  check(!D.includes("report.native31_members_added"),"No obsolete report native31 field");
  has(D,'native31_files_added:0',"Legacy return zero remains separately qualified");
  has(contract.binding_stream.qualification,"not the new native count19","Legacy zero qualification explicit");
  for(const name of ["provider_requests","native_processes","original_bytes_rewritten","missing_originals_synthesized","native_raw_members_added"])
    check(cfg[name]===0&&D.includes("report."+name+"===0"),"No new action or synthesis "+name);
  for(const tag of ["ORIGINAL18_NATIVE_RAW_BEGIN","ORIGINAL18_NATIVE_RAW_CHUNK","ORIGINAL18_NATIVE_RAW_COMPLETE"]){
    has(N,tag,"Literal native decoder marker "+tag);has(p.exporter.raw,tag,"Literal native producer marker "+tag);
  }
  has(N,'expectedChunkBytes',"Literal native decoder supports pinned chunk width");
  has(p.component.raw,'self.export("stage", "01-audit")',"Only current audit stage bundle exported");
  has(p.component.raw,'self.observed_compiler("before-native")',"Compiler-before observation retained");
  has(p.component.raw,'self.observed_compiler("after-native")',"Compiler-after observation retained");
  has(p.component.raw,'self.stage(1, "audit", row, "CURRENT356_AUDIT_ONLY_COMPLETION")',"Native call is only stage01 audit");
  for(const marker of ["OLDEST_AUDIT_CURRENT356_SOURCE","OLDEST_AUDIT_CURRENT356_CUSTODY"]){
    has(p.host.raw,marker,"Producer marker "+marker);has(V,marker,"Actual control marker "+marker);
  }
  check(spec.source_files.length+3===14,"Actual source gate count14 from11 fixed rows plus own3");
  has(V,'source.value.selected_files===14',"Actual marker source-count14");
  has(V,'c.whole_current356_verified===true&&c.direct_runtime_cache_verified===true',"Whole356 and direct R95 custody joined");
  has(V,'c.request_counts.current_job_metadata_requests===1&&c.request_counts.parent_archive_endpoint_requests===1&&c.request_counts.parent_storage_transfers===1',"One current parent intake counters only");
  has(V,'I.artifacts_metadata.total_count===1&&artifacts.length===1',"Single actual current primary required");
  has(V,'DISABLED_BY_EXACT_SOURCE_NO_COMPANION',"No nonexistent optional companion assumed");
  has(V,'current_output_archive_body_requests===0&&I.current_output_archive_bodies_held===false',"New artifact bodies remain unrequested");
  has(V,'original_log_acquisition_requests===1',"One genuine saved original LOG required");
  has(V,'primary_binding_body:"ARTIFACT_ONLY"',"Primary binding body remains artifact-only");
  has(V,'NOT_EXPORTED_REPORT_METADATA_ONLY_NO_RESERIALIZED_RAW_HASH_CLAIM',"Export report raw identity not reconstructed");
  has(V,'a.state==="ROOT_BOUND_ONE_CURRENT356_FOR_ONLY_OLDEST_AUDIT"',"Exact active host state");
  has(V,'I.activation_delta.length===2',"Exactly two-path current activation");
  has(p.workflow.raw,"include-hidden-files: true","Primary retains hidden files");
  has(p.workflow.raw,"compression-level: 0","Primary uncompressed retention");
  has(p.workflow.raw,"if: always()","Failure collection and upload preserved");
  has(V,'for(const n of [2,3,5,6])',"Checkout/source/collection/upload metadata gates");
  has(V,'x.number===4&&x.conclusion==="success"',"Native step success required for successful outcome");
  const template=JSON.parse(s.template.raw),dt=JSON.parse(s.decoder_template.raw),nt=JSON.parse(s.native_decoder_template.raw);
  check(Object.keys(template).length===17,"Actual input template has exact17 external fields");
  for(const [name,key]of [["host_source","host"],["host_spec","spec"],["host_workflow","workflow"]])
    check(template[name].body===p[key].raw&&same(template[name].record,p[key].record),"Fixed producer text in current template "+name);
  check(Object.values(template.execution).every(v=>v===null),"All future actual execution tuple fields NULL");
  for(const name of ["terminal_jobs","activation","root_source_review","fresh_clearance","original_log","native_decoder","binding_decoder","artifacts_metadata_original"])
    check(template[name].body===null&&template[name].record===null,"Current raw external unbound "+name);
  for(const name of ["activation_delta","artifacts_metadata","current_output_archive_body_requests","current_output_archive_bodies_held","original_log_acquisition_requests"])
    check(template[name]===null,"Current actual scalar or metadata unbound "+name);
  check(dt.log===null&&dt.expected.source_commit===null&&dt.expected.run_id===null&&dt.expected.attempt===null&&dt.expected.log_record===null&&dt.expected.require_both===true,"Binding decoder genuine input remains NULL with full two-original gate");
  check(dt.prefix===cfg.prefix&&dt.first_transfer_id===cfg.first_transfer_id,"Binding input template exact namespace");
  check(nt.log===null&&nt.options.expectedLog===null&&nt.options.expectedChunkBytes===32768&&!Object.hasOwn(nt.options,"expectedFiles"),"Native decoder input remains NULL without invented observed count");
  check(nt.success_count===19&&same(nt.success_members.slice().sort(),wanted),"Native input template separate prospective19 contract");
  check(same(contract.binding_stream.members,cfg.members)&&contract.binding_stream.native_raw_members_added===0,"Contract actual binding paths and zero extra native members");
  check(contract.output.artifact_count===1&&contract.output.companion==="DISABLED_BY_EXACT_SOURCE_NO_COMPANION","Contract primary-only output");
  check(contract.current_input_template.field_count===17&&contract.current_input_template.current_native_admission===null,"Contract unbound actual authority");
  check(contract.scope.native_admission_by_host_verifier===false,"Native admission stays with separate native evidence review");
  check(Object.values(I.operations).every(v=>v===0)&&Object.values(contract.operations).every(v=>v===0),"No actual/synthetic decoder or verifier, provider, native, ref, or old-suite invocation");
  return {schema:"p196-oldest-audit-actual-control-source-checks-v1",status:"PASS_SOURCE_ONLY_NO_ACTUAL_OR_FIXTURE_INVOCATION",
    checks,check_count:checks.length,selected:Object.fromEntries(Object.entries(s).map(([k,v])=>[k,v.record])),
    producers:Object.fromEntries(Object.entries(p).map(([k,v])=>[k,v.record])),inverse:I.inverse.record,
    counts:{complete_pairs:7,stages:38,positions:41,current_input_fields:17,native_success_files:19,separate_binding_files:2},
    current_actual_input_invocations:0,current_synthetic_input_invocations:0,native_acceptance:false,provider_requests:0,archive_requests:0,native_runs:0,ref_changes:0};
}
