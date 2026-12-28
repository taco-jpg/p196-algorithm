(async function reproduce(inputs, readExactOrdinaryText){
const H=eval(await readExactOrdinaryText(inputs.hash_utilities.H)),G=eval(await readExactOrdinaryText(inputs.hash_utilities.G));
const same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
async function full(pin){const text=await readExactOrdinaryText(pin);if(!same(G.textPin(text),pin))throw Error("Full text identity mismatch "+pin.git_blob);let value;try{value=JSON.parse(text);}catch{}return {pin,text,...(value===undefined?{}:{value})};}
const F={},Refs={},P={};for(const [k,pin] of Object.entries(inputs.files))F[k]=await full(pin);for(const [k,pin] of Object.entries(inputs.ordinary_references))Refs[k]=await full(pin);for(const [k,pin] of Object.entries(inputs.programs))P[k]=(await full(pin)).text;
const C=inputs.config,N=eval(P.metadata_generator)(F,C,H,G),D=eval(P.control_generator)(F,C,N,inputs.original_constant_spans,inputs.original_function_spans,P.source_guard,G),W=eval(P.workflow_generator)(F,C,N,D,G),A=eval(P.inverse_api_generator)(F,C,N,D,W,Refs,G,H);
const values={driver:D.driver.pin,assembler:D.assembler.pin,outer:W.outer.pin,workflow:W.workflow.pin,inverse:G.textPin(JSON.stringify(A.inverse,null,2)+"\n"),api:G.textPin(JSON.stringify(A.api,null,2)+"\n")};
for(const [k,pin] of Object.entries(values))if(!same(pin,inputs.expected[k]))throw Error("Generated "+k+" mismatch");
const checks=eval(P.static_verifier)(F,C,N,D,W,Refs,H,G),closure=eval(P.closure_verifier)(F,N,D,W,Refs,A,H,G);
if(checks.failed.length||closure.failed.length||checks.check_count!==inputs.expected.static_count||closure.check_count!==inputs.expected.closure_count)throw Error("Verification mismatch");
return {schema:"e8-postseven-late-preparation-reproduction-result-v1",status:"PASS_PURE_STATIC",generated_pins:values,static_checks:checks.check_count,complete_inverse_api_checks:closure.check_count,failed:0,compiler_or_checker_invocations:0,original_acquisition:0,opaque_reads:0,runtime_or_ref_actions:0};
})