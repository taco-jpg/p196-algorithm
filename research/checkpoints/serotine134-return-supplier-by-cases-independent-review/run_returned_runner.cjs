"use strict";
module.exports=function reproduce(read){
 const loadModule=name=>{const m={exports:{}};Function("module","exports",read(name))(m,m.exports);return m.exports;};
 const hashText=loadModule("hash_runtime.cjs").hashText,manifest=JSON.parse(read("INPUTS_MANIFEST.json")),artifactChecks=[];
 const check=(id,pass)=>artifactChecks.push({id,pass:pass===true});
 const raw=manifest.parts.map(p=>{const text=read(p.path),pin=hashText(text),part=JSON.parse(text);check("fragment_pin:"+p.path,["bytes","sha256","git_blob"].every(k=>pin[k]===p[k]));check("fragment_index:"+p.path,part.index===p.index);return part.chunk;}).join("");
 const pin=hashText(raw);check("whole_input_pin",["bytes","sha256","git_blob"].every(k=>pin[k]===manifest.input_pin[k]));
 const input=JSON.parse(raw),helpers=loadModule("source_helpers.cjs"),source=loadModule("check_source.cjs")(input,hashText,helpers),reports={};
 for(const s of source.summaries)reports[s.short]=JSON.parse(read(s.short+"/COMBINED_REVIEW.json"));
 const contracts=loadModule("check_reports.cjs")(input,reports,helpers,source),saved=JSON.parse(read("CHECKS.json")),savedContracts=JSON.parse(read("REPORT_CONTRACT_CHECKS.json"));
 check("exact_returned_source_checks",JSON.stringify(source)===JSON.stringify(saved));
 check("exact_returned_contract_checks",JSON.stringify(contracts)===JSON.stringify(savedContracts));
 check("all_reports_source_only",Object.values(reports).every(r=>r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.native_acceptance===false));
 check("original_audits_preserved",Object.values(reports).every(r=>r.audit.commit!==r.source.commit));
 const failed=artifactChecks.filter(c=>!c.pass);
 return{schema:"p196-independent-three-supplier-returned-reproduction-v1",status:source.checks_failed||contracts.checks_failed||failed.length?"FAIL":"PASS",source_checks_passed:source.checks_passed,source_checks_failed:source.checks_failed,contract_checks_passed:contracts.checks_passed,contract_checks_failed:contracts.checks_failed,artifact_checks_passed:artifactChecks.length-failed.length,artifact_checks_failed:failed.length,artifact_checks:artifactChecks,source_groups:source.groups,native_acceptance:false};
};
