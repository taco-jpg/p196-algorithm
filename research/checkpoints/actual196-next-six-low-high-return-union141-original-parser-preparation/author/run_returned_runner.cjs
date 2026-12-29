module.exports = function runReturned(manifestText,texts,H){
 const M=JSON.parse(manifestText),pinChecks=[];if(M.input_count!==50||M.inputs.length!==50)throw Error("Expected50 complete ordinary inputs");
 const alias={};for(const r of M.inputs){const s=texts[r.id];if(typeof s!=="string")throw Error("Missing full input "+r.id);const p=H(s),ok=p.bytes===r.bytes&&p.sha256===r.sha256&&p.git_blob===r.git_blob;pinChecks.push({id:r.id,alias:r.alias,pass:ok});if(!ok)throw Error("Input pin mismatch "+r.id);alias[r.alias]=s;}
 const current={},binding={};for(const [k,v]of Object.entries(alias)){if(k.startsWith("current."))current[k.slice(8)]=v;if(k.startsWith("binding."))binding[k.slice(8)]=v;}
 const input={current};for(const name of ["baselineParser","baselineStatic","baselineContract","baselineGenuine","controller","workflow","scope","types","union","oldUnion","runtimeBinding","descriptor","admission"])input[name]=alias[name];
 input.targets=Array.from({length:6},(_,i)=>({source:alias["targets."+i+".source"],audit:alias["targets."+i+".audit"],review:alias["targets."+i+".review"]}));
 const sourceModule={exports:{}},bindingModule={exports:{}};
 if(JSON.stringify(H(current["check_source.cjs"]))!==JSON.stringify(M.source_checker_pin)||JSON.stringify(H(binding["binding/check_binding.cjs"]))!==JSON.stringify(M.binding_checker_pin))throw Error("Checker pins");
 new Function("module",current["check_source.cjs"])(sourceModule);new Function("module",binding["binding/check_binding.cjs"])(bindingModule);
 const source=sourceModule.exports(input,H),actualBinding=bindingModule.exports({core:current,binding},H);
 return{schema:"p196-six-parser-whole-returned-reproduction-v1",source,binding:actualBinding,input_pin_checks:pinChecks,checks_passed:source.checks_passed+actualBinding.checks_passed+pinChecks.filter(r=>r.pass).length,checks_failed:source.checks_failed+actualBinding.checks_failed+pinChecks.filter(r=>!r.pass).length,source_parser_invocations:0,synthetic_parser_invocations:0,original_requests:0,native_processes:0};
};
