(function assembleUpperTailPreparation03(index,bodyBySha,H,G){
 const same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),out={};
 for(const [role,pin]of Object.entries(index.roles)){const text=bodyBySha[pin.git_blob];if(typeof text!=="string"||!same(G.textPin(text),pin))throw Error("Complete ordinary input "+role);out[role]={pin,text};}
 out.runtime_bodies={};for(const row of index.ordinary_runtime){const text=bodyBySha[row.pin.git_blob];if(typeof text!=="string"||!same(G.textPin(text),row.pin))throw Error("Complete runtime input "+row.path);out.runtime_bodies[row.path]={pin:row.pin,text};}
 out.index=index;return out;
})