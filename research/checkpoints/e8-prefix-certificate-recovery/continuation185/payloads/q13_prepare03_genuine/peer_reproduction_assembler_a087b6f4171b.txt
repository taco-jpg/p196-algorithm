(function reproduceQ13Prepare03Peer(index,ordinary,H,G){
 const get=pin=>{const s=ordinary[pin.git_blob];if(typeof s!=="string")throw Error("Missing complete ordinary body "+pin.git_blob);const p=G.textPin(s);if(JSON.stringify(H.canon(p))!==JSON.stringify(H.canon(pin)))throw Error("Ordinary identity mismatch "+pin.git_blob);return s;};
 const fresh=JSON.parse(get(index.fresh_canonical_inputs));
 const input={roles:index.roles,primary:index.primary,extra:index.extra,fresh};
 const outputs={};
 for(const name of ["controls","contract","physical"]){const f=eval(get(index.sections[name].verifier));const out=f(input,ordinary,H,G);const text=JSON.stringify(out,null,2)+"\n";const p=G.textPin(text);if(JSON.stringify(H.canon(p))!==JSON.stringify(H.canon(index.sections[name].checks)))throw Error("Complete peer output mismatch "+name);outputs[name]={pin:p,passed:out.passed,failed:out.failed};}
 return{schema:"p196.q13.prepare03.peer-reproduction.v1",status:"EXACT_THREE_FULL_PEER_OUTPUTS",candidate:index.candidate,outputs,independent_passed:Object.values(outputs).reduce((n,x)=>n+x.passed,0),failed:Object.values(outputs).reduce((n,x)=>n+x.failed,0),runtime:0,compiler:0,accepted_replay:0,network:0};
})
