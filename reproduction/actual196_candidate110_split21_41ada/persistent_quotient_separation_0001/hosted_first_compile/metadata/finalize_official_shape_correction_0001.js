function finalizeGuardedShapeCorrection(input,H) {
 const s=JSON.parse(JSON.stringify(input.state)),j=x=>JSON.stringify(x,null,2)+"\n",pin=f=>({bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob});
 function put(path,raw){s.raw[path]=raw;s.files[path]={path,mode:"100644",...H.pinText(raw)};return s.files[path];}
 put("metadata/apply_official_shape_correction_0001.js",input.builder_source);
 put("metadata/official_shape_correction_0001_input_reference.json",j(input.input_reference));
 put("validation/check_official_shape_correction_0001.js",input.checker_source);
 put("validation/official_shape_correction_0001_checks.json",j(input.checks));
 put("metadata/finalize_official_shape_correction_0001.js",input.finalizer_source);
 const excluded=["source_manifest.json","review_request.json","owned_decoder/review_request.json"];
 const manifest=JSON.parse(JSON.stringify(input.before.manifest));
 manifest.files=Object.values(s.files).filter(x=>!excluded.includes(x.path)).sort((a,b)=>a.path.localeCompare(b.path));manifest.file_count=manifest.files.length;
 manifest.retained_history.official_shape_correction_0001={parent_commit:input.parent_commit,Root_partial_commit:input.Root_partial_commit,old480_paths_retained:true,history_aliases:s.history_aliases,prior_Root_passes:826,prior_comparisons_replayed:0,delta:"official_shape_correction_0001.json"};
 put("source_manifest.json",j(manifest));s.manifest=manifest;
 const r=s.request,d=s.decoder_request;
 function refreshDescriptors(o){for(const [k,v]of Object.entries(o))if(v&&typeof v==="object"&&!Array.isArray(v)&&v.path&&v.git_blob&&s.files[v.path])o[k]={...v,...pin(s.files[v.path])};}
 refreshDescriptors(r);refreshDescriptors(d);
 r.required_review_fields.plan_sha256=s.files["plan.json"].sha256;r.required_review_fields.coordinator_sha256=s.files["run_first_compile.py"].sha256;r.required_review_fields.source_manifest_sha256=s.files["source_manifest.json"].sha256;
 r.required_typed_values=JSON.parse(JSON.stringify(r.required_review_fields));
 r.retained_prior_metadata_comparisons=JSON.parse(JSON.stringify(input.before.request.current_metadata_comparisons));
 r.current_metadata_comparisons={path:"validation/official_shape_correction_0001_checks.json",...pin(s.files["validation/official_shape_correction_0001_checks.json"]),scope:"31 new affected-delta comparisons; all prior accepted comparisons retained without replay"};
 r.official_shape_correction={path:"official_shape_correction_0001.json",...pin(s.files["official_shape_correction_0001.json"])};
 r.Root_partial_review={commit:input.Root_partial_commit,path:"history/official_shape_correction_0001/Root_partial_review.json",...pin(s.files["history/official_shape_correction_0001/Root_partial_review.json"])};
 r.current_review_scope="Only four repaired official fixed-file identity rows and propagated current hashes. Adopt 227 exact-derivative and 599 current-data Root comparisons without replay.";
 d.required_review_fields.plan_sha256=s.files["plan.json"].sha256;d.required_review_fields.source_manifest_sha256=s.files["source_manifest.json"].sha256;
 d.official_shape_correction={path:"official_shape_correction_0001.json",...pin(s.files["official_shape_correction_0001.json"])};
 d.current_review_scope="Unchanged decoder and producer bytes. Rebind only the corrected current plan and manifest; no decoder invocation or donor check replay.";
 put("review_request.json",j(r));put("owned_decoder/review_request.json",j(d));
 return s;
}
return {finalizeGuardedShapeCorrection};