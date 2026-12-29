"use strict";
function runFiles(files){
 const hm={exports:{}};new Function("module",files["hash_runtime.cjs"])(hm);const H=hm.exports.H,manifest=JSON.parse(files["INPUTS_MANIFEST.json"]),artifacts=[];
 function pin(path,expected){const p=H(files[path]);if(p.bytes!==expected.bytes||p.sha256!==expected.sha256||p.git_blob!==expected.git_blob)throw Error("Publication pin mismatch: "+path);artifacts.push({path,...p,pass:true});}
 for(const p of manifest.programs)pin(p.path,p);
 let serialized="";for(const p of manifest.parts){pin(p.path,p);const part=JSON.parse(files[p.path]);if(part.index!==p.index||part.chunk.length!==p.characters)throw Error("Part identity");serialized+=part.chunk;}
 if(serialized.length!==manifest.input_characters)throw Error("Assembled input length");
 const input=JSON.parse(serialized),sm={exports:{}},bm={exports:{}},cm={exports:{}},dm={exports:{}};
 new Function("module",files["serialization.cjs"])(sm);new Function("module",files["build_case.cjs"])(bm);new Function("module",files["check_source.cjs"])(cm);new Function("module",files["check_binding.cjs"])(dm);
 const source=cm.exports.run(input,H,sm.exports,bm.exports.buildCase),binding=dm.exports.run(input,H);
 if(JSON.stringify(source)!==JSON.stringify(JSON.parse(files["CHECKS.json"])))throw Error("Source result differs");
 if(JSON.stringify(binding)!==JSON.stringify(JSON.parse(files["BINDING_CHECKS.json"])))throw Error("Binding result differs");
 if(source.checks_failed||binding.checks_failed)throw Error("Current author check failure");
 return {schema:"native117-complete-returned-receiver-author-reproduction-v1",source_commit:input.actual_source.commit,binding_commit:input.actual_binding.commit,source_checks:source.checks_passed,binding_checks:binding.checks_passed,checks_failed:0,artifact_binding_checks:artifacts.length,complete_ordinary_references:Object.keys(input.refs).length,complete_core_files:Object.keys(input.files).length,complete_binding_files:Object.keys(input.binding_files).length,whole_returned_cjs:true,receiver_invocations:0,validator_invocations:0,transcript_parser_invocations:0,native_processes:0,original_or_archive_requests:0,source_result:source,binding_result:binding,artifact_bindings:artifacts};
}
module.exports={runFiles};
