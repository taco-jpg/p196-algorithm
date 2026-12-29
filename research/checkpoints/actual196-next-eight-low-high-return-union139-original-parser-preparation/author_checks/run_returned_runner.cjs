"use strict";
function loadCjs(code){const module={exports:{}};new Function("module","exports",code.replace(/^#![^\n]*\n/,""))(module,module.exports);return module.exports;}
function run(P){
 const H=loadCjs(P.programs["hash_runtime.cjs"]).H,A=loadCjs(P.programs["assemble_input.cjs"]).assemble(P.manifest,p=>P.inputs[p],H);
 const source=loadCjs(P.programs["check_source.cjs"]).run(A.input,H),binding=loadCjs(P.programs["check_binding.cjs"]).run(A.input,H);
 return {schema:"p196-fixed-eight-parser-returned-author-v1",parser_core:P.manifest.parser_core,parser_binding:P.manifest.parser_binding,source,binding,assembly:{checks:A.checks,checks_passed:A.checks_passed,checks_failed:A.checks_failed},summary:{source_checks:source.checks_passed,binding_checks:binding.checks_passed,checks_passed:source.checks_passed+binding.checks_passed,checks_failed:source.checks_failed+binding.checks_failed,complete_input_checks:A.checks_passed,input_failures:A.checks_failed,actual_parser_invocations:0,synthetic_parser_invocations:0,candidate_program_execution:0,original_requests:0,archive_requests:0,native_processes:0,opaque_body_reads:0,ref_mutations:0}};
}
module.exports={run};
if(typeof require==="function"&&require.main===module){
 const fs=require("fs"),path=require("path"),root=path.resolve(__dirname,".."),manifest=JSON.parse(fs.readFileSync(path.join(__dirname,"INPUTS_MANIFEST.json"),"utf8")),inputs={},programs={};
 for(const e of manifest.entries)inputs[e.path]=fs.readFileSync(path.join(root,e.path),"utf8");
 for(const n of ["hash_runtime.cjs","assemble_input.cjs","check_source.cjs","check_binding.cjs"])programs[n]=fs.readFileSync(path.join(__dirname,n),"utf8");
 const result=run({manifest,inputs,programs});process.stdout.write(JSON.stringify(result,null,2)+"\n");if(result.summary.checks_failed||result.summary.input_failures)process.exitCode=1;
}
