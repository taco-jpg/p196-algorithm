function ReproduceFifthNative03Collector(bundle,H,G){
 const verifier=eval("("+bundle.verifier_text+")"),inputs=JSON.parse(bundle.inputs_text),bodies=bundle.bodies;
 const actual=verifier({pins:inputs.inputs,bodies},H,G),text=JSON.stringify(actual,null,2)+"\n";
 if(actual.failed_count!==0)throw Error("collector static failure");
 const pin=G.textPin(text);
 if(bundle.expected_checks&&!["git_blob","sha256","bytes"].every(k=>pin[k]===bundle.expected_checks[k]))throw Error("static reproduction identity");
 return{status:"PASS",check_count:actual.check_count,checks:pin,verifier:G.textPin(bundle.verifier_text),inputs:G.textPin(bundle.inputs_text),compiler_calls:0,original_requests:0,runtime_calls:0};
}
