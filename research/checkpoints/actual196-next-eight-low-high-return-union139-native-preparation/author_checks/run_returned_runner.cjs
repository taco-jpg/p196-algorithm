"use strict";
function loadCjs(body){const module={exports:{}};new Function("module","exports",body.replace(/^#![^\n]*\n/,""))(module,module.exports);return module.exports;}
function run(payload){
 const H=loadCjs(payload.programs["hash_runtime.cjs"]).H;
 const a=loadCjs(payload.programs["assemble_input.cjs"]).assemble(payload.manifest,p=>payload.inputs[p],H);
 const s=loadCjs(payload.programs["check_source.cjs"]).run(a.input.source,H);
 const m=loadCjs(payload.programs["check_metadata.cjs"]).run(a.input.source,H);
 const b=loadCjs(payload.programs["check_binding.cjs"]).run(a.input.binding);
 const summary={schema:"p196-fixed-eight-low-high-return-returned-author-v1",source_commit:payload.manifest.source_commit,binding_commit:payload.manifest.binding_commit,source_checks:s.checks_passed,metadata_checks:m.checks_passed,binding_checks:b.checks_passed,checks_passed:s.checks_passed+m.checks_passed+b.checks_passed,checks_failed:s.checks_failed+m.checks_failed+b.checks_failed,assembly_checks:a.checks_passed,assembly_failures:a.checks_failed,complete_values:payload.manifest.entry_count,ordinary_references:payload.manifest.whole_text_reference_count,portable_parts:payload.manifest.part_count,opaque_body_reads:0,candidate_program_executions:0,parser_invocations:0,native_calls:0,original_requests:0,archive_requests:0,ref_mutations:0};
 return {summary,source:s,metadata:m,binding:b,assembly:{checks_passed:a.checks_passed,checks_failed:a.checks_failed,checks:a.checks}};
}
module.exports={run};
if(typeof require==="function"&&require.main===module){
 const fs=require("fs"),path=require("path"),root=path.resolve(__dirname,"..");
 const manifest=JSON.parse(fs.readFileSync(path.join(__dirname,"INPUTS_MANIFEST.json"),"utf8")),inputs={},programs={};
 for(const e of manifest.entries)for(const p of e.parts)inputs[p.path]=fs.readFileSync(path.join(root,p.path),"utf8");
 for(const n of ["hash_runtime.cjs","assemble_input.cjs","check_source.cjs","check_metadata.cjs","check_binding.cjs"])programs[n]=fs.readFileSync(path.join(__dirname,n),"utf8");
 const result=run({manifest,inputs,programs});process.stdout.write(JSON.stringify(result,null,2)+"\n");if(result.summary.checks_failed||result.summary.assembly_failures)process.exitCode=1;
}
