function assemblePersistentRegisterSupport(I, stage3, task, history, H) {
  const O=JSON.parse(JSON.stringify(stage3.files));
  const put=(path,value)=>{const raw=typeof value==="string"?value:JSON.stringify(value,null,2)+"\n";return O[path]={raw,pin:H.pinText(raw),new_raw:true};};
  for(const[path,f]of Object.entries(I))O["donor_inputs/"+path]={raw:f.raw,pin:f.pin,new_raw:false,origin:{commit:task.donor.commit,path:task.donor.prefix+"/"+path}};
  for(const row of stage3.files["checkout_payload_index.json"].value.entries)O["checkout_payloads/"+row.sha256]={pin:{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},new_raw:false};
  for(const[path,d]of Object.entries(stage3.derivations))put("derivations/"+path.replaceAll("/","__")+".json",d);
  const old=I["owned_decoder/decode_owned_original.js"].raw,cur=O["owned_decoder/decode_owned_original.js"].raw;
  const spans=[["sha256Bytes","function sha256Bytes(","function decode"],["encode","  function encode(","  function decode("],
    ["decode","  function decode(","  const D="],["sameObject","  function sameObject(","  function header("],
    ["header","  function header(","  const files={}"],["whole_UTF8_gate","  const MAX_ORIGINAL_LOG_UTF8_BYTES","  const alphabet="]];
  const records=[];
  for(const[name,start,end]of spans){
    const cut=s=>{const a=s.indexOf(start),b=s.indexOf(end,a+start.length);if(a<0||b<0)throw Error("Missing preserved decoder span "+name);return{offset:a,raw:s.slice(a,b)};};
    const a=cut(old),b=cut(cur),same=a.raw===b.raw;
    records.push({name,donor_utf16_offset:a.offset,current_utf16_offset:b.offset,donor:H.pinText(a.raw),current:H.pinText(b.raw),status:same?"PASS":"FAIL"});
  }
  if(records.some(x=>x.status!=="PASS"))throw Error("Current decoder byte helper changed");
  put("validation/current_decoder_spans.json",{schema:"p196.persistent_register.current_decoder_spans.v1",
    donor:I["owned_decoder/decode_owned_original.js"].pin,current:O["owned_decoder/decode_owned_original.js"].pin,records,
    unchanged_byte_helpers:5,whole_UTF8_gate_unchanged:true,decoder_evaluations:0,fixtures:0});
  for(const[name,raw]of Object.entries(history.constructor_sources))put("construction/"+name,raw);
  put("construction/identity_helper_factory.js",history.hash_source);
  put("construction/task_input_reference.json",task);
  put("history/author_display_shape_incident.json",history.display_incident);
  put("history/retained_source_directory_and_helper_lessons.json",{
    schema:"p196.persistent_register.retained_operational_history.v1",
    source_directory:{corrected_donor:task.donor.commit,Root_delta_adoption:task.donor.Root_current_operations_adoption,
      original_donor:"56b212f5781231590c6e55718954915a75d70db7",
      note:"The original DepthThree workflow selected the wrong sibling source directory. The exact corrected current donor is used, and this packet binds both sparse checkout and upload to the original generic source directory."},
    helper_aliases:{paths:["helpers/download_bootstrap_artifacts.py","helpers/restore_runtime_portable.py"],
      note:"The restorer consumes these aliases; identical root copies alone are insufficient. Both exact forms are present."},
    timeout_change:{donor:{compile:60,kernel:60,audit:60},current:{compile:120,kernel:120,audit:60},
      exact_new_helper_and_receipt_derivation:true,old_processes_replayed:0},
    source_API_selector:{aggregate_review:task.independent_API_commit,selector:"generic_donor",
      note:"The focused aggregate top-level module is not used as the stage-1 target. The genuine Root generic adoption binds the original source and exact nested peer."},
    prior_checks_replayed:0,subject_calls:0});
  put("validation/exact_derivative_construction_checks.json",{schema:"p196.persistent_register.constructed_derivatives.v1",
    records:stage3.construction_checks,passed:stage3.construction_checks.length,failed:0,source_program_evaluations:0,
    note:"Only the new literal source transformations and their positional inverses were evaluated. Accepted source/API proofs and validators were not invoked."});
  put("metadata/inert_preparation_custody.json",{schema:"p196.persistent_register.inert_preparation_custody.v1",
    data_checkpoint:history.checkpoint1,source:task.source,source_commit:task.source_commit,
    independent_source_API:task.independent_API_commit,Root_source_API:task.root_API_commit,
    accepted_source_comparisons_adopted:632,accepted_static_observations_adopted:18,old_checks_replayed:0,
    actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_object:null,
    compiler_calls:0,kernel_calls:0,decoder_calls:0,producer_calls:0,original_calls:0,ref_calls:0,activation_owner:"Root"});
  put("README.md","# PersistentPrefixRegister0001 inert first compilation\n\nThe exact unchanged 7,372-byte source is bound to its genuine generic source/API adoption and the 13 accepted Core dependencies (14 modules including the target). This package prepares one 120-second target compilation, one 120-second same-object kernel replay and one 60-second fresh imported audit of five ordered endpoints. Each proof process retains the 8 GiB address-space bound; Lean uses one thread, stack 262144 and fatal warnings. No proof or source was evaluated during preparation.\n\nThe generic source/API is the generic_donor selector inside the exact 309b049a aggregate review, cross-bound by Root's distinct 0652573d generic adoption. The later focused source and numeric candidate are not the stage-1 subject. Stage 2 requires a genuinely accepted stage-1 object.\n\nAll 26 accepted source/object files and both runtime tools remain unchanged. Seven current source/API inputs produce 35 restoration paths, 36 compile protections and 58 official protections. Both required helpers/ aliases are present. The original source-directory inventory contains five top-level files, all covered by sparse checkout and byte-verified before compilation; historical constructor/result files are retained as bytes only.\n\nThe theorems preserve acceptance for the supplied DFA and its optional center, expose the two-label register view and conditional invariant lifting. No invariant existence, numeric-candidate correspondence or P196 result is asserted. Future activation, original intake and decoder execution are Root-owned and require independent current operations/decoder acceptance. All actual fields remain null.\n");
  return {...stage3,files:O,decoder_span_checks:records};
}