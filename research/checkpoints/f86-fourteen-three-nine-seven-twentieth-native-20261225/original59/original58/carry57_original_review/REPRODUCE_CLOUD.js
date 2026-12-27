"use strict";
/* Pure saved-data reproduction. No network, filesystem or project process. */
function reproduceCarry57Review(prepared,actual,H,C){
 const E=JSON.parse(prepared["CONTEXT.json"]),root=JSON.parse(actual["ROOT_INPUT.json"]);
 const V=eval(prepared["VERIFY_CARRY57_ORIGINAL.js"]+"\nverifyCarry57Original");
 const input={context:E,actual:root.actual,original_log:actual[root.files.original_log],active_pins_text:actual[root.files.active_pins],control_review_text:actual[root.files.current_control_review],control_review_commit:root.control_review_commit,run_metadata:JSON.parse(actual[root.files.run_metadata]),job_metadata:JSON.parse(actual[root.files.job_metadata]),reference:Object.fromEntries(Object.keys(E.reference_bindings).map(p=>[p,prepared["reference/"+p]])),decoder_source:prepared["COMPACT_PROJECTION_CODEC.js"]};
 const result=V(input,H,C),decoded=result.decoded_files||result.files||[];
 delete result.decoded_files;delete result.files;
 result.selected_original_files=decoded.map(r=>({path:"selected_originals/"+r.path,bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1,crc32:r.crc32,original_zip_mode:r.original_zip_mode,original_zip_mode_raw:r.original_zip_mode_raw,original_permission_mode:r.original_permission_mode}));
 return result;
}
