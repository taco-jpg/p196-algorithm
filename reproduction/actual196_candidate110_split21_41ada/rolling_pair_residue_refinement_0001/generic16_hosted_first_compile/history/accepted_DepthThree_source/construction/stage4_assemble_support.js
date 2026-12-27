function assembleDepthThreeSupport(D, stage3, task, history, H) {
 const O=JSON.parse(JSON.stringify(stage3.files)),C=stage3.config;
 const put=(path,value)=>{const raw=typeof value==="string"?value:JSON.stringify(value,null,2)+"\n";O[path]={raw,pin:H.pinText(raw),new_raw:true};return O[path];};
 const old=k=>D["donor_inputs/"+k],manifest=JSON.parse(old("source_manifest.json").raw);
 for(const [k,r]of Object.entries(D))O["donor_inputs/"+k.replace(/^donor_inputs\//,"")]={raw:r.raw,pin:r.pin,new_raw:false};
 for(const row of O["checkout_payload_index.json"].value.entries)O["checkout_payloads/"+row.sha256]={pin:{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},new_raw:false};
 const refPaths=["reference/accepted_Concrete21_decoder_peer.json","reference/accepted_Concrete21_operations_peer.json","reference/accepted_Concrete21_Root_adoption.json","reference/accepted_SevenCell_decoder_peer.json","reference/accepted_SevenCell_operations_peer.json","reference/reviewed_NN22_decoder_peer.json","reference/reviewed_NN22_operations_peer.json"];
 for(const path of refPaths){const row=manifest.files.find(x=>x.path===path);if(!row)throw Error("Missing genuine donor lineage alias "+path);O[path]={pin:{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},new_raw:false};}
 O["reference/accepted_Guarded_actual_FULL_review.json"]={raw:old("reference/accepted_Guarded_actual_FULL_review.json").raw,pin:old("reference/accepted_Guarded_actual_FULL_review.json").pin,new_raw:false};
 for(const [path,d]of Object.entries(stage3.derivations))put("derivations/"+path.replaceAll("/","__")+".json",d);
 const rawOld=old("owned_decoder/decode_owned_original.js").raw,rawNew=O["owned_decoder/decode_owned_original.js"].raw;
 const spans=[
  ["sha256Bytes","function sha256Bytes(","function decode"],
  ["encode","  function encode(","  function decode("],
  ["decode","  function decode(","  const D="],
  ["sameObject","  function sameObject(","  function header("],
  ["header","  function header(","  const files={}"],
  ["whole_UTF8_gate","  const MAX_ORIGINAL_LOG_UTF8_BYTES","  const alphabet="]
 ];
 const checks=[];
 for(const [name,start,end]of spans){
  const cut=s=>{const a=s.indexOf(start),b=s.indexOf(end,a+start.length);if(a<0||b<0)throw Error("Missing literal span "+name);return{offset:a,text:s.slice(a,b)};};
  const a=cut(rawOld),b=cut(rawNew),same=a.text===b.text;
  checks.push({name,donor_utf16_offset:a.offset,current_utf16_offset:b.offset,donor:H.pinText(a.text),current:H.pinText(b.text),status:same?"PASS":"FAIL",source_only:true});
 }
 if(checks.some(x=>x.status!=="PASS"))throw Error("Decoder helper span differs");
 put("validation/current_decoder_spans.json",{schema:"p196.depth_three_alias.current_unchanged_decoder_spans.v1",donor:old("owned_decoder/decode_owned_original.js").pin,current:O["owned_decoder/decode_owned_original.js"].pin,records:checks,helpers_unchanged:5,whole_UTF8_gate_unchanged:true,decoder_calls:0});
 put("history/author_construction_inverse_selector_0001.json",history.inverse);
 put("history/author_display_selector_incidents.json",history.inspection);
 put("history/prepublication_role_descriptor_completion.json",{scope:"Metadata completion before any current packet publication.",before:stage3.files["owned_decoder/role_projection.json"].pin,note:"The earlier stage2 capsule preserves inherited donor descriptors. Stage3 role projection uses current exact producer and decoder identities; all executable source remains the recorded exact derivative.",current:O["owned_decoder/role_projection.json"].pin,subject_calls:0});
 put("construction/stage1_build_data.js",history.stage1);
 put("construction/stage2_derive_programs.js",history.stage2);
 put("construction/stage3_bind_plan_and_coordinator.js",history.stage3);
 put("construction/identity_helper_factory.js",history.hash);
 put("validation/exact_derivative_construction_checks.json",{schema:"p196.depth_three_alias.constructed_derivatives.v1",records:stage3.construction_checks,passed:stage3.construction_checks.length,failed:0,note:"These are current construction forward/inverse records; no subject program or accepted donor validator was invoked.",source_program_evaluations:0});
 put("inputs/canonical_parent_source_directory.json",history.canonicalDirectoryRaw);
 put("metadata/source_only_custody.json",{schema:"p196.depth_three_alias.inert_preparation_custody.v1",stage1_checkpoint:"7f5492f255ab0e8a6c94c2fab1ecadf48ae6764c",stage2_and3_checkpoint:"dd61bd31a7526162fb215a0bb0ab99868d9cb15f",current_target_source:task.source,source_API:task.independent_API_commit,Root_source_API:task.root_API_commit,source_API_checks_adopted:53,Root_API_checks_adopted:13,old_checks_replayed:0,mathematical_source_unchanged:true,subject_compiler_kernel_producer_decoder_original_archive_ref_calls:0,activation_owner:"Root",actual_source_commit:null,actual_run_id:null,actual_job_id:null});
 put("README.md","# DepthThreeAliasSeparation0001 inert first compilation\n\nThis packet binds the exact 2,317-byte accepted source/API to the inherited 13-module Core closure. It prepares one 60-second target compile, one separately receipted 60-second same-object kernel check and one 60-second imported audit of three ordered endpoints. Each proof process retains the 8 GiB, one-thread, 262144 KiB stack and fatal-warning limits.\n\nThe 35 restoration inputs preserve all 13 accepted source/object pairs and the two accepted runtime tools. Current source/API evidence replaces only the seven target-specific preparation inputs. The resulting compile and official protection maps contain 36 and 58 paths. The supplied positive acceptance, arbitrary single machine, Closed and Safe premises remain explicit. This is not an invariant-existence or P196 acceptance claim.\n\nNo source, compiler, kernel, runtime, producer, decoder, fixture, original, archive or ref action was invoked during preparation. Root owns later independent source adoption, activation, one original intake and one decoder. Both bootstrap helper paths and their helpers/ aliases are present. Construction and descriptor histories remain explicit; accepted source/API and donor proofs were not replayed.\n");
 return{...stage3,files:O,decoder_span_checks:checks};
}
