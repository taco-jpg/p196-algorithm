async function ReproduceSeamIntake02(read,H,G){
 const inputs=JSON.parse(await read("31dbf21f136d7cc2d2580f7ae1f52869c49250c7"));
 const I={};for(const[role,pin]of Object.entries(inputs.bodies)){const text=await read(pin.git_blob);if(JSON.stringify(G.textPin(text))!==JSON.stringify(pin))throw Error("ordinary identity "+role);I[role]={pin,text};}
 const code=await read(inputs.verifier.git_blob);if(JSON.stringify(G.textPin(code))!==JSON.stringify(inputs.verifier))throw Error("verifier identity");
 return eval("("+code+")")(I,H,G);
}
