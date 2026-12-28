export function reproduce(files){
 const pins={"AUTHOR_INPUTS.json":{"bytes":283398,"sha256":"fb7e6c906a1d0b26bdf0915dfa8545e2fae03451f5bc54e0df4e0d7cd2897f84","git_blob":"ac667a9fbc3f13a3269a907b2446336431ee64d8"},"API_BINDINGS.json":{"bytes":10642,"sha256":"6056a2848e06ef78a8b3a7427dbc8f93a74567e38c44c05a54f25ae11ad9add7","git_blob":"7bca4b4ae988145d665e395bef8df143185a8290"},"check_source.js":{"bytes":8388,"sha256":"72c39faf1ec3781352c2c3077536f5880ec8d600d6eb4d3b61b4606051cd7c36","git_blob":"d025b226c9659eff59eb66a1683775674a288d0c"},"hash_runtime.js":{"bytes":7630,"sha256":"330683e993e73a983546604df9750664650c36c937d2c8f1ef2456af32d36ffd","git_blob":"054d3a51b3522e239823caa5a9da42ab8c835ad3"}};
 const hm={exports:{}};new Function("module",files["hash_runtime.js"])(hm);const H=hm.exports.H;
 const bindings=Object.entries(pins).map(([name,p])=>({name:"returned artifact "+name,pass:JSON.stringify(H(files[name]))===JSON.stringify(p)}));
 if(bindings.some(x=>!x.pass))throw new Error("Artifact pin mismatch");
 const input=JSON.parse(files["AUTHOR_INPUTS.json"]),api=JSON.parse(files["API_BINDINGS.json"]);
 const cm={exports:{}};new Function("module",files["check_source.js"])(cm);const current=cm.exports.run(input,H);
 const checks=[...current.checks,...bindings,{name:"returned exact API",pass:JSON.stringify(input.api)===JSON.stringify(api)}];
 return {status:checks.every(x=>x.pass)?"PASS":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,current_author_checks:current.passed,returned_artifact_checks:bindings.length+1,lean_invocations:0,prior_suite_replays:0,checks};
}
