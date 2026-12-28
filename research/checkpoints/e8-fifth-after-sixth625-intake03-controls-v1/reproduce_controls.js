function reproduceFifthAppend03(spec,bodies){
 const source=key=>{const p=spec[key],s=bodies[p.git_blob];if(typeof s!=="string")throw Error("Missing "+key);return s;};
 const load=key=>{if(key==="RootRecoveryUtilitiesSource")return source("recovery_utility");if(key==="RootGitObjectIntegrityUtilitiesSource")return source("integrity_utility");throw Error("Unknown utility "+key);};
 const G=eval(source("integrity_utility"));
 for(const [role,p]of Object.entries(spec)){const s=bodies[p.git_blob];if(typeof s!=="string"||JSON.stringify(G.textPin(s))!==JSON.stringify(p))throw Error("Reproducer pin "+role);}
 const I=JSON.parse(source("inputs")),parse=eval("("+source("parser")+")"),result=eval("("+source("verifier")+")")(I,bodies,G,parse),actual=JSON.stringify(result,null,2)+"\n";
 if(actual!==source("checks")||result.failed!==0)throw Error("Complete check result differs");
 return{schema:"p196.e8-fifth-after-sixth625-intake03.author-static-reproduction.v1",status:"EXACT_FULL_OUTPUT_REPRODUCED",verifier:spec.verifier,inputs:spec.inputs,checks:spec.checks,full_output_pin:G.textPin(actual),passed:result.passed,failed:result.failed,accepted_code_executed:false,runtime_actions:0,original_requests:0};
}
