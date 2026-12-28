function reproduce(b){
 const load=key=>key==="RootRecoveryUtilitiesSource"?b.recovery_helper:undefined;
 const G=eval(b.hash_helper),generate=eval("("+b.generator+")"),verify=eval("("+b.verifier+")");
 const c=JSON.parse(b.config),api=JSON.parse(b.api);
 const generated=generate(c,b.baseline_publisher,b.baseline_workflow,G.textPin);
 if(generated.publisher!==b.publisher||generated.workflow!==b.workflow)throw Error("Complete executable output mismatch");
 if(JSON.stringify(generated.inverse)!==JSON.stringify(JSON.parse(b.inverse)))throw Error("Exact inverse mismatch");
 const checks=verify(c,generated,{publisher:b.baseline_publisher,workflow:b.baseline_workflow},api,G.textPin);
 if(JSON.stringify(checks)!==JSON.stringify(JSON.parse(b.checks)))throw Error("Complete saved check result mismatch");
 return {status:"PASS",complete_outputs:["publisher","workflow","inverse","checks"],check_count:checks.check_count,original_requests:0,runtime_invocations:0};
}
