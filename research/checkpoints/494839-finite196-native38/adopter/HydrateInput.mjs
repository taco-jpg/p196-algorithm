async function hydrateFinite196Native38AdopterInput(mapWrapper,readRaw,H){
 const M=JSON.parse(mapWrapper.raw);if(!H.equal(H.textPin(mapWrapper.raw),mapWrapper.pin)||M.schema!=="P196_NATIVE38_ADOPTER_INPUT_MAP_V1")throw Error("Exact Native38 map required");
 const cache=new Map(),reads=[];async function one(name,pin){let w=cache.get(pin.git_blob);if(!w){w=await readRaw(pin);if(!w||typeof w.raw!=="string"||!H.equal(H.textPin(w.raw),pin)||!H.equal(w.pin,pin))throw Error("Whole input identity "+name);w={raw:w.raw,pin};cache.set(pin.git_blob,w);reads.push({name,pin,whole_read:true});}else if(!H.equal(w.pin,pin))throw Error("Conflicting pin "+name);return w;}
 const input={schema:M.input_schema,documents:{},retained_native37_documents:{}};
 for(const group of ["documents","retained_native37_documents"])for(const [name,pin]of Object.entries(M[group]))input[group][name]=await one(group+"/"+name,pin);
 return{input,readback:{schema:"P196_NATIVE38_ADOPTER_MAP_HYDRATION_READBACK_V1",input_map:mapWrapper.pin,current_roles:Object.keys(M.documents).length,retained_roles:Object.keys(M.retained_native37_documents).length,unique_documents:cache.size,whole_bytes:reads.reduce((n,r)=>n+r.pin.bytes,0),reads,actual_builder_invocations:0,original_endpoint_requests:0}};
}
