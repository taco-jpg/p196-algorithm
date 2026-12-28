(function assembleHeldDiagnostic(index,ordinaryBodies,G,H){
 const equal=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const result={};for(const[name,pin]of Object.entries(index.bodies)){
  const text=ordinaryBodies[pin.git_blob];if(typeof text!=="string"||!equal(G.textPin(text),pin))throw Error("complete ordinary body mismatch: "+name);
  result[name]={pin,text};
 }
 return result;
})