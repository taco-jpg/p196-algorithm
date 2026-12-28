"use strict";
module.exports=function reproduce(read){
 const hm={exports:{}};new Function("module",read("hash_runtime.cjs"))(hm);const H=hm.exports.H;
 const manifest=JSON.parse(read("INPUT_REFERENCES.json")),refs={},bindings=[];
 function verify(file,pin){const text=read(file),actual=H(text);if(!["bytes","sha256","git_blob"].every(k=>actual[k]===pin[k]))throw Error("Whole artifact mismatch: "+file);bindings.push({file,...actual});return text;}
 for(const r of manifest.references)refs[r.id]={origin:r.origin,pin:{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob},text:verify(r.file,r)};
 for(const p of manifest.programs)verify(p.file,p);
 const meta=JSON.parse(read(manifest.metadata_file)),cfg=manifest.config;
 const input={config:cfg,refs:Object.fromEntries(manifest.program_reference_ids.map(id=>[id,refs[id]])),metadata:meta.new_origin_metadata,actual_tree:meta.current_preparation_tree};
 const finalInput={config:cfg,author_final:manifest.author_final,author_final_metadata:meta.author_final_metadata,core_tree:meta.current_preparation_tree,metadata:meta.final_metadata,refs:Object.fromEntries(manifest.final_reference_ids.map(id=>[id,refs[id]]))};
 function mod(name){const m={exports:{}};new Function("module",read(name))(m);return m.exports;}
 const results=[mod("check_programs_and_bindings.cjs")(input,H),mod("check_custody_and_api.cjs")(input,H),mod("check_final_bindings.cjs")(finalInput,H)];
 const report=JSON.parse(read("CONTROL_REVIEW.json")),contract=JSON.parse(refs["runtime/CONTROL_REVIEW_CONTRACT.json"].text);
 const rc=mod("check_report.cjs")(report,contract,results);
 const names=["CHECK_PROGRAMS.json","CHECK_CUSTODY_API.json","CHECK_FINAL_BINDINGS.json"];
 for(let i=0;i<3;i++)if(JSON.stringify(results[i])!==JSON.stringify(JSON.parse(read(names[i]))))throw Error("Returned current checker differs: "+names[i]);
 if(JSON.stringify(rc)!==JSON.stringify(JSON.parse(read("CHECK_REPORT.json"))))throw Error("Returned report checker differs");
 if(results.some(x=>x.checks_failed)||rc.checks_failed)throw Error("Current check failed");
 return {schema:"p196-native117-next2-current-returned-reproduction-v1",reviewed_commit:cfg.core,source_checks:results.reduce((n,r)=>n+r.checks_passed,0),report_checks:rc.checks_passed,checks_failed:0,artifact_bindings:bindings.length,artifact_failures:0,ordinary_reference_count:manifest.reference_count,ordinary_reference_bytes:manifest.reference_bytes,complete_commonjs_execution:true,aggregate_input_hash:false,native_processes:0,original_requests:0,archive_requests:0,opaque_body_reads:0,parser_invocations:0};
};
