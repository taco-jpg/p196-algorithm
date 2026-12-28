function ReproducePostSevenIntake02(ordinaryTextByBlob,H,G){
 const inputDescriptor=JSON.parse(ordinaryTextByBlob["473b65dc605f7271282a454ce23bfb6b1560a004"]);
 const I={};for(const[role,pin]of Object.entries(inputDescriptor.bodies)){const text=ordinaryTextByBlob[pin.git_blob];if(typeof text!=="string")throw Error("Missing full ordinary body "+role);const p=G.textPin(text);if(p.git_blob!==pin.git_blob||p.sha256!==pin.sha256||p.bytes!==pin.bytes)throw Error("Identity "+role);I[role]={pin,text};}
 const source=ordinaryTextByBlob[inputDescriptor.verifier.git_blob];if(G.textPin(source).sha256!==inputDescriptor.verifier.sha256)throw Error("Verifier");
 const result=eval("("+source+")")(I,H,G);if(result.fail!==0)throw Error("Static verification failed");return result;
}
