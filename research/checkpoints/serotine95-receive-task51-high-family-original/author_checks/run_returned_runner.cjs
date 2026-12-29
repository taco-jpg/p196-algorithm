"use strict";
function run(files){
 const load=name=>{const m={exports:{}};new Function("module",files[name])(m);return m.exports;};
 const H=load("hash_runtime.cjs").H,manifest=JSON.parse(files["INPUTS_MANIFEST.json"]);
 const assembled=load("assemble_input.cjs").assemble(files,manifest,H),input=assembled.input;
 const source=load("check_source.cjs").run(input,H,load("serialization.cjs"),load("build_case.cjs").buildCase);
 const binding=load("check_binding.cjs").run(input,H),expected=JSON.parse(files["CHECKS.json"]),checks=[...assembled.checks];
 const same=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 for(const [name,p]of Object.entries(JSON.parse(files["ARTIFACT_BINDINGS.json"]).files)){checks.push({id:"returned-artifact:"+name,pass:same(H(files[name]),p)});}
 checks.push({id:"source-results-exact",pass:same(source,expected.source)});
 checks.push({id:"binding-results-exact",pass:same(binding,expected.binding)});
 const failures=[...source.failures,...binding.failures,...checks.filter(x=>!x.pass)];
 return{schema:"native117-task51-high-family-returned-author-reproduction-v1",source_checks:source.checks_passed,binding_checks:binding.checks_passed,artifact_checks:checks.length,checks_passed:source.checks_passed+binding.checks_passed+checks.filter(x=>x.pass).length,checks_failed:failures.length,failures,artifact_results:checks,source,binding,execution:{current_author_cjs:1,receiver:0,validator:0,native:0,original:0,transcript_parser:0,archive:0,opaque:0,ref:0,old_suites:0}};
}
module.exports={run};
