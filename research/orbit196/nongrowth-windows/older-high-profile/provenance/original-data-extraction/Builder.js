/* SOURCE CONSTRUCTION ONLY. Does not invoke Python, a reader, a decoder or any provider. */
function buildOlderHighOriginalDataPacket(input,U) {
  const need=(x,m)=>{if(!x)throw Error("OlderHighDataBuilder: "+m);};
  const id=body=>U.rawIdentity(U.utf8Encode(body,33554432));
  const wrap=body=>({body,record:id(body)});
  const json=x=>JSON.stringify(x,null,2)+"\n";
  const F=input.fixed,parts=input.parts;
  for(const [k,w] of Object.entries(F)){need(w&&typeof w.body==="string","whole fixed "+k);U.assertIdentity(id(w.body),w.record,k);}
  const old=JSON.parse(F.parent_spec.body), admission=JSON.parse(F.admission.body);
  const directory="research/checkpoints/serotine90-zero-gap-predecessor/older-high-original-data-extraction";
  const target={module:"P196.Direct196Nongrowth.OlderHighAdjacentBounds",
    source_path:"P196/Direct196Nongrowth/OlderHighAdjacentBounds.lean",
    object_path:"P196/Direct196Nongrowth/OlderHighAdjacentBounds.olean",
    source:admission.accepted_modules["P196.Direct196Nongrowth.OlderHighAdjacentBounds"].source,
    object:admission.accepted_modules["P196.Direct196Nongrowth.OlderHighAdjacentBounds"].object};
  const rel={transport:"helpers/custody_transport.py",gate:"helpers/standalone_gate.py",
    exporter:"helpers/raw_stage_export.py",admission:"authority/root-prefix-admission.original.json",
    projection:"authority/accepted-context-projection.original.json",
    selected_source:"authority/OlderHighAdjacentBounds.source.original.lean",
    compact_authority:"authority/compact-custody-authority.original.json",
    producer_spec:"producer/foundation177-spec.original.json",
    parent_spec:"producer/foundation222-compact-intake-spec.original.json"};
  const fixedFiles=Object.fromEntries(Object.entries(rel).map(([k,p])=>[k,{path:directory+"/"+p,record:F[k].record}]));
  const sourceFiles=Object.entries(rel).map(([k,p])=>({path:directory+"/"+p,...F[k].record}));
  const workflow={name:"DATA ONLY original admitted OlderHighAdjacentBounds extraction",
    job_key:"older_high_original_data",job_name:"Original admitted source and object bytes only",
    packet_directory:directory,controller_path:directory+"/older_high_data.py",
    spec_path:directory+"/data-spec.json",inactive_path:directory+"/workflow.inactive.yml",
    active_path:".github/workflows/serotine90-older-high-original-data.yml",activation_path:directory+"/run-activation.json"};
  const nonarchive=16777216,whole=old.parent.artifact.bytes,payload=whole+nonarchive;
  const spec={
    schema:"p196-older-high-original-data-spec-v1",state:"SOURCE_BOUND_DATA_ONLY_PARENT_AND_ADMISSION_FIXED",
    repository:old.repository,branch:old.branch,workflow,
    mode:"RECOVER_ORIGINAL_ADMITTED_BYTES_NO_NATIVE",target,parent:old.parent,producer:old.producer,
    compact_intake:old.compact_intake,
    fixed_files:fixedFiles,source_files:sourceFiles,source_file_count:sourceFiles.length,
    source_preflight_count:sourceFiles.length+3,source_runtime_file_count:sourceFiles.length+4,
    current_job_metadata:old.current_job_metadata,
    paths:{output_directory:"p196-older-high-original-data-evidence",
      archive:"original/current408-compact-artifact.zip",partial:"original/UNVERIFIED-current408-compact-artifact.zip",
      binding:"data-artifact-bindings.json",current_primary_binding:"parent408/primary-artifact-bindings.original.json",
      current_compact_binding:"parent408/compact-bindings.original.json",current_creation:"parent408/compact-creation.original.json"},
    limits:{prepare_wall_seconds:1800,download_wall_seconds:600,http_seconds:60,chunk_bytes:1048576,
      parent_max_archive_bytes:old.limits.parent_max_archive_bytes,parent_expanded_bytes:old.limits.parent_expanded_bytes,
      parent_zip_entries:8,small_json_bytes:16777216,minimum_free_bytes_before_intake:3221225472,
      address_space_bytes:2147483648,collection_wall_seconds:120,collection_file_limit:256,
      collection_total_bytes:1073741824,nonarchive_bytes:nonarchive},
    raw_export:{small_input_bytes:2097152,raw_export_wall_seconds:60,raw_export_stream_max_bytes:2097152,
      raw_export_max_files:3,raw_export_chunk_bytes:12288,console_max_bytes:2097152,
      receipt_max_bytes:131072,aggregate_raw_bytes:target.source.bytes+target.object.bytes+131072},
    project_files:2,expected_raw_files:3,native_processes:0,runtime_installations:0,project_object_rebuilds:0,
    whole_wrapper_copies:1,physical_inner_archive_copies:0,ilean_synthesized:false,
    output_budget:{whole_original_wrapper_bytes:whole,nonarchive_upper_bound_bytes:nonarchive,
      payload_upper_bound_bytes:payload,binding_upper_bound_bytes:1048576,
      archive_envelope_upper_bound_bytes:payload+1048576+257*2304+65536,
      output_archive_cap_bytes:1073741824,qualified_not_an_observed_output:true},
    future:{source_commit:null,base_commit:null,run_id:null,job_id:null,attempt:null,terminal_outcome:null,
      root_source_review:null,first_data_intake_clearance:null,output_artifact:null,output_binding:null,
      selected_original_source:null,selected_original_object:null},
    qualification:{
      original_object_bytes_required:true,recompile_allowed:false,native_acceptance_is_historical:true,
      compact_authority_is_custody_only:true,root_prefix_admission_is_object_authority:true,
      current_parent_body_held:false,first_data_only_intake_separate_from_native_and_closed_log:true,
      original_epoch_preserved_separately_from_restored_byte_identity:true,
      inherited_helpers_not_called_for_native_execution:true,whole_inner_verified_streaming_no_physical_copy:true,
      every_inner_leaf_authenticated_before_selected_raw_export:true,
      unobserved_ilean_cannot_be_synthesized:true,partial_exports_do_not_admit_new_mathematics:true}
  };
  const out={};
  const specW=out["data-spec.json"]=wrap(json(spec));
  const slice=(s,start,end)=>{const a=s.indexOf(start);need(a>=0&&s.indexOf(start,a+start.length)<0,"unique start "+start);const b=s.indexOf(end,a+start.length);need(b>a,"end "+end);return s.slice(a,b).trimEnd()+"\n";};
  const oldHost=F.donor_controller.body,tr=F.transport.body;
  const replacements={
    "@@SPEC_GIT@@":specW.record.computed_git_blob,
    "@@TRANSPORT@@":JSON.stringify(F.transport.record),
    "@@GATE@@":JSON.stringify(F.gate.record),
    "@@EXPORTER@@":JSON.stringify(F.exporter.record),
    "@@VERIFIED_MODULE@@":slice(oldHost,"def verified_module(","\nh = verified_module("),
    "@@COMPLETE_RECORD@@":slice(oldHost,"def complete_record(","\ndef original_json("),
    "@@ORIGINAL_JSON@@":slice(oldHost,"def original_json(","\ndef native_pin("),
    "@@CURRENT_JOB@@":slice(tr,"    def current_job(","    def response_parent(")
      .replace("p196-original18-retained314-remaining4-current-job-binding-v1","p196-older-high-data-current-job-binding-v1"),
    "@@RESPONSE_PARENT@@":slice(tr,"    def response_parent(","    def acquire(")
      .replaceAll("DIAGNOSTIC_PARENT","ORIGINAL_COMPACT_DATA")
      .replaceAll("Diagnostic parent","Original compact").replaceAll("diagnostic parent","original compact")
      .replaceAll("original302","original compact")
      .replace('self.counts["parent_storage_transfers"] = 1','require(self.counts["parent_storage_transfers"] == 0, "Storage transfer already attempted")\n        self.counts["parent_storage_transfers"] = 1')
      .replaceAll("p196-original18-remaining5","p196-older-high-original-data"),
    "@@ACQUIRE@@":slice(tr,"    def acquire(","    def zip_members(")
      .replaceAll("DIAGNOSTIC_PARENT","ORIGINAL_COMPACT_DATA")
      .replaceAll("Diagnostic parent","Original compact").replaceAll("diagnostic parent","original compact")
      .replaceAll("original302","original compact"),
    "@@BOUNDED_JSON@@":slice(oldHost,"    def bounded_json(","    def wrapper_members("),
    "@@WRAPPER_MEMBERS@@":slice(oldHost,"    def wrapper_members(","    def authenticate_reusable177(")
      .replace("p196-foundation222-exact-compact-upload-root-v1","p196-older-high-data-exact-compact-upload-root-v1"),
    "@@VALIDATE_COMPACT_ORIGINALS@@":slice(oldHost,"    def validate_compact_originals(","    def materialize_runtime(")
      .replaceAll('self.spec["runtime_archive_record"]','self.producer_spec["runtime_archive_record"]')
      .replaceAll('self.spec["runtime"]["manifest_sha256"]','self.producer_spec["runtime"]["manifest_sha256"]')
      .replaceAll("parent177/","parent408/")
  };
  let controller=parts.prelude+parts.class+parts.tail;
  for(const [key,val] of Object.entries(replacements)){
    need(controller.split(key).length===2,"one construction token "+key);controller=controller.replace(key,()=>val);
  }
  need(!controller.includes("@@"),"all construction tokens closed");
  const cw=out["older_high_data.py"]=wrap(controller);
  const expr=s=>"$"+"{{ "+s+" }}";
  const wf=[
    "name: "+workflow.name,"on:","  push:","    branches:","      - "+old.branch,"    paths:","      - "+workflow.active_path,
    "permissions:","  contents: read","  actions: read","concurrency:","  group: older-high-original-data-once","  cancel-in-progress: false",
    "jobs:","  "+workflow.job_key+":","    name: "+workflow.job_name,"    runs-on: ubuntu-latest","    timeout-minutes: 40",
    "    env:",'      PYTHONDONTWRITEBYTECODE: "1"',"      LC_ALL: C","    steps:",
    "      - name: Checkout exact DATA-only sources","        uses: actions/checkout@v4","        with:","          fetch-depth: 2",
    "          persist-credentials: false","          sparse-checkout-cone-mode: false","          sparse-checkout: |",
    "            /.github/workflows/","            /"+directory+"/",
    "      - name: Verify exact DATA scope and separate first-intake authority",
    "        shell: bash","        run: |","          set -euo pipefail",
    '          test "$(git hash-object '+workflow.controller_path+')" = "'+cw.record.computed_git_blob+'"',
    '          test "$(git hash-object '+workflow.spec_path+')" = "'+specW.record.computed_git_blob+'"',
    "          python "+workflow.controller_path+" preflight",
    "      - name: Recover original admitted bytes without native execution","        id: extract","        shell: bash",
    "        env:","          GH_TOKEN: "+expr("github.token"),"        run: |","          set -euo pipefail","          ulimit -v 2097152",
    "          timeout --signal=TERM --kill-after=3s 1830s python "+workflow.controller_path+" run",
    "      - name: Preserve whole-wrapper custody and honest partial DATA evidence","        id: collect","        if: always()",
    "        shell: bash","        run: |","          set -euo pipefail","          ulimit -v 2097152",
    "          timeout --signal=TERM --kill-after=3s 150s python "+workflow.controller_path+" collect",
    "      - name: Upload DATA-only original custody","        id: data","        if: always()","        uses: actions/upload-artifact@v4",
    "        with:","          name: older-high-original-data-"+expr("github.run_id")+"-"+expr("github.run_attempt"),
    "          path: "+expr("runner.temp")+"/"+spec.paths.output_directory,
    "          include-hidden-files: true","          compression-level: 0","          if-no-files-found: error","          retention-days: 14",""].join("\n");
  const ww=out["workflow.inactive.yml"]=wrap(wf);
  const activation={schema:"p196-older-high-original-data-activation-v1",state:"INACTIVE_SOURCE_ONLY",
    repository:old.repository,branch:old.branch,workflow_name:workflow.name,job_key:workflow.job_key,job_name:workflow.job_name,
    workflow_path:workflow.active_path,workflow_git_blob:ww.record.computed_git_blob,spec_git_blob:specW.record.computed_git_blob,
    controller_git_blob:cw.record.computed_git_blob,parent_artifact_id:old.parent.artifact.id,
    base_commit:null,root_host_review:null,fresh_carrier_clearance:null};
  out["run-activation.json"]=wrap(json(activation));
  for(const [k,p]of Object.entries(rel))out[p]=F[k];
  const pool={},pairs=[];
  const pair=(path,before,after,mode,beforePath)=>{
    if(before)pool[before.record.computed_git_blob]=before;
    pool[after.record.computed_git_blob]=after;
    const steps=mode==="COPY"?[]:[{stage:1,operation:"REPLACE_COMPLETE_SOURCE",before_offset:0,
      before_length:before?before.body.length:0,after_offset:0,after_length:after.body.length,
      removed:before?before.body:"",inserted:after.body}];
    pairs.push({path,before_path:beforePath??null,before_record:before?.record??null,after_record:after.record,mode,
      steps,forward_source_record:after.record,inverse_source_record:before?.record??null});
  };
  pair("older_high_data.py",F.donor_controller,cw,"MUTATION","foundation222_host.py");
  pair("data-spec.json",F.parent_spec,specW,"MUTATION","host-spec.json");
  pair("workflow.inactive.yml",F.donor_workflow,ww,"MUTATION","workflow.inactive.yml");
  pair("run-activation.json",F.donor_inactive,out["run-activation.json"],"MUTATION","run-activation.json");
  for(const [k,p]of Object.entries(rel))pair(p,F[k],out[p],"COPY","literal:"+F[k].record.computed_git_blob);
  const inverse={schema:"p196-older-high-data-complete-source-inverse-v1",
    status:"SOURCE_ONLY_COMPLETE_BEFORE_AFTER_AND_INVERSE",
    body_pool:pool,pairs,pair_count:pairs.length,stage_count:4,position_count:4,
    representation:"Four explicit complete-source replacements plus nine literal body copies. Both complete bodies are retained for every pair.",
    current_execution:null,provider_requests:0,native_processes:0,actual_reader_invocations:0,decoder_invocations:0};
  return {schema:"p196-older-high-data-source-construction-v1",directory,files:out,spec,activation,
    inverse:wrap(json(inverse)),reused_slices:replacements,
    builder_invocations:1,actual_execution:null,provider_requests:0,native_processes:0,
    actual_reader_invocations:0,decoder_invocations:0,closed_source_gate_invocations:0};
}
