function checkThirdPreimageOuter(final,stage,parent,H){
 const checks=[],eq=(id,a,b)=>checks.push({id,pass:JSON.stringify(a)===JSON.stringify(b),actual:a,expected:b}),f=final.files,c=final.config,manifest=final.manifest;
 eq("manifest_file_count",manifest.files.length,Object.keys(f).length-3);eq("manifest_own_count",manifest.file_count,manifest.files.length);
 eq("manifest_schema_consumed",manifest.schema,"p196-hosted-rolling-pair-residue-memory-0001-source-manifest-v1");
 eq("manifest_package",manifest.package,c.package);eq("manifest_source_pin",manifest.source,c.source);eq("manifest_parent_source_commit",manifest.source_commit,c.source_commit);
 eq("manifest_exclusion_set",Object.keys(f).filter(p=>!manifest.files.some(r=>r.path===p)).sort(),["owned_decoder/review_request.json","review_request.json","source_manifest.json"].sort());
 const seen=new Set();for(const row of manifest.files){eq("manifest_pin:"+row.path,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},f[row.path].pin);eq("manifest_mode:"+row.path,row.mode,"100644");if(typeof f[row.path].raw==="string"&&!seen.has(row.git_blob)){seen.add(row.git_blob);eq("current_whole_raw_identity:"+row.path,H.pinText(f[row.path].raw),f[row.path].pin);}}
 for(const d of stage.derivations)eq("frozen_current_program:"+d.path,f[d.path].pin,stage.files[d.path].pin);
 for(const row of parent.files)eq("prepared_source_alias:"+row.path,f["prepared_source/"+row.path].pin,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob});
 eq("source_alias_pair",f["compile_source/"+c.name+".lean.txt"].pin,f["prepared_source/"+c.name+".lean"].pin);
 eq("parent_count23",parent.files.length,23);eq("parent_commit_exact",parent.commit,c.source_commit);eq("parent_prefix_exact",parent.prefix,c.source_prefix);
 eq("current_ops_field_count",final.operations_request.required_review_fields_count,Object.keys(final.required_operations_fields).length);eq("current_decoder_field_count",final.decoder_request.required_review_fields_count,Object.keys(final.required_decoder_fields).length);
 eq("ops_manifest_pin",final.required_operations_fields.source_manifest_sha256,f["source_manifest.json"].pin.sha256);eq("decoder_manifest_pin",final.required_decoder_fields.source_manifest_sha256,f["source_manifest.json"].pin.sha256);
 eq("ops_outer_manifest_descriptor",final.operations_request.source_manifest,{path:"source_manifest.json",...f["source_manifest.json"].pin});eq("decoder_outer_manifest_descriptor",final.decoder_request.source_manifest,{path:"source_manifest.json",...f["source_manifest.json"].pin});
 eq("ops_fields_copy",final.operations_request.required_review_fields,final.required_operations_fields);eq("decoder_fields_copy",final.decoder_request.required_review_fields,final.required_decoder_fields);
 for(const[k,v]of Object.entries(stage.required_operations_fields))if(k!=="source_manifest_sha256")eq("unchanged_current_ops_field:"+k,final.required_operations_fields[k],v);
 for(const[k,v]of Object.entries(stage.required_decoder_fields))if(k!=="source_manifest_sha256")eq("unchanged_current_decoder_field:"+k,final.required_decoder_fields[k],v);
 eq("current_review_only",final.operations_request.execution_authorized,false);eq("source_unchanged",final.operations_request.source_proof_unchanged,true);
 eq("independent_review_required",final.operations_request.decoder_review_required,true);eq("decoder_uninvoked",final.decoder_request.decoder_evaluation_authorized,false);
 eq("current_counts",manifest.counts,stage.counts);eq("unmeasured_bounds",final.operations_request.resource_measurements,null);
 eq("current_successes1133",final.current_checks,1133);eq("retained_initial_failure",final.operations_request.preserved_failed_rows,1);eq("unresolved0",final.operations_request.unresolved_failures,0);
 const failures=checks.filter(x=>!x.pass);return{schema:c.base_schema+"-outer-packet-checks-v1",status:failures.length?"FAIL":"PASS",passed:checks.length-failures.length,failed:failures,checks,subject_calls:0,old_validators_replayed:0};
}
return checkThirdPreimageOuter;
