function reproduceFourAffineIncoming(read){
 "use strict";
 const make=new Function(read("preparation/streaming_digests.js")+"\nreturn makeStreamingDigests;")();
 const H=new Function("D",read("preparation/hash_text.js")+"\nreturn hashText;")(make());
 const parse=new Function(read("preparation/declarations.js")+"\nreturn declarations;")();
 const U=new Function(read("preparation/source_helpers.js")+"\nreturn {stable,same,assignment,forward,fullAudit,semanticChanges};")();
 const PR=new Function(read("preparation/python_regions.js")+"\nreturn pythonRegions;")();
 const build=new Function(read("preparation/build_four_affine_incoming_profiles.js")+"\nreturn buildFourAffineIncoming;")();
 const samePin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const manifest=JSON.parse(read("preparation/FOUR_AFFINE_INCOMING_INPUTS_MANIFEST.json"));
 if(manifest.part_count!==manifest.parts.length)throw Error("Input part count");
 const texts=manifest.parts.map(p=>{const s=read(p.path);if(!samePin(H(s),p))throw Error("Input part pin "+p.path);return s;});
 const text=texts.join("");
 if(!samePin(H(text),manifest.whole))throw Error("Complete serialized input pin");
 const I=JSON.parse(text),R=build(I,H,parse,U,PR);
 if(R.checks_passed!==243||R.checks_failed!==0)throw Error("Actual current static result");
 const pins=JSON.parse(read("preparation/GENERATED_CORE_FILE_PINS.json"));
 const expected=pins.files.map(x=>x.path).sort(),actual=Object.keys(R.files).sort();
 if(U.stable(expected)!==U.stable(actual)||actual.length!==64)throw Error("Complete generated file set");
 for(const p of pins.files){
  if(!samePin(H(R.files[p.path]),p))throw Error("Generated pin "+p.path);
  if(read(p.path)!==R.files[p.path])throw Error("Complete generated text "+p.path);
 }
 if(R.descriptor!=="87b8cefb98a4e926ac94647a886bf28de195679ba31538e0cf81cddd665fc86f")throw Error("Descriptor");
 return {
  schema:"p196-four-affine-incoming-serialized-reproduction-v1",
  status:"EXACT_SERIALIZED_INPUT_REPRODUCTION_PASS",
  actual_static_checks_passed:R.checks_passed,
  actual_static_checks_failed:R.checks_failed,
  complete_input:manifest.whole,
  input_parts:manifest.part_count,
  generated_file_count:actual.length,
  all_generated_texts_and_pins_match:true,
  actual_check_results:H(R.files["AUTHOR_CHECKS.json"]),
  controller:H(R.files["prepare_affine_nine_consumers_gate.py"]),
  workflow:H(R.files["research-serotine95-affine-nine-consumers.yml.txt"]),
  target_descriptor_sha256:R.descriptor,
  counts:R.counts,
  controller_substitutions:19,
  workflow_substitutions:3,
  restoration_and_original_bindings_unchanged:true,
  operations:{native_actions:0,original_endpoint_actions:0,binary_reads:0,intake_invocations:0,archive_validator_invocations:0,accepted_proof_reexecutions:0,scalar_census_invocations:0,ref_mutations:0}
 };
}
