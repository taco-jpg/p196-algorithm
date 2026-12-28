(async function reproducePeer(inputs,readExactOrdinaryText){
const H=eval(await readExactOrdinaryText(inputs.hash_utilities.H)),G=eval(await readExactOrdinaryText(inputs.hash_utilities.G)),eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),C={};
for(const [role,pin]of Object.entries(inputs.files)){const text=await readExactOrdinaryText(pin);if(!eq(G.textPin(text),pin))throw Error("Input mismatch "+role);C[role]={pin,text};}
const code=await readExactOrdinaryText(inputs.verifier);if(!eq(G.textPin(code),{git_blob:inputs.verifier.git_blob,sha256:inputs.verifier.sha256,bytes:inputs.verifier.bytes}))throw Error("Verifier mismatch");
return eval(code)(C,inputs.verification_context,H,G);
})