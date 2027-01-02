async function hydrateNative46AdopterInput(mapWrapper,readPinned,H){
 const need=(v,n)=>{if(!v)throw Error("Native46 immutable hydration: "+n);};
 need(mapWrapper&&typeof mapWrapper.raw==="string"&&H.equal(H.textPin(mapWrapper.raw),mapWrapper.pin),"complete current input map");
 const m=JSON.parse(mapWrapper.raw);
 need(m.schema==="P196_NATIVE46_ADOPTER_INPUT_MAP_V1"&&m.input_schema==="P196_FINITE196_NATIVE46_ADOPTION_BUILDER_INPUT_V1","current input map schema");
 const memo=new Map();
 const read=async pin=>{const key=pin.git_blob+":"+pin.bytes+":"+pin.sha256;if(memo.has(key))return memo.get(key);const w=await readPinned(pin);need(w&&typeof w.raw==="string"&&H.equal(w.pin,pin)&&H.equal(H.textPin(w.raw),pin),"whole exact document "+pin.git_blob);const out={pin,raw:w.raw};memo.set(key,out);return out;};
 const isPin=v=>v&&typeof v==="object"&&!Array.isArray(v)&&Object.keys(v).length===3&&/^[0-9a-f]{40}$/.test(v.git_blob)&&Number.isSafeInteger(v.bytes)&&/^[0-9a-f]{64}$/.test(v.sha256);
 const expand=async value=>{if(isPin(value))return await read(value);if(Array.isArray(value)){const out=[];for(const v of value)out.push(await expand(v));return out;}if(value&&typeof value==="object"){const out={};for(const k of Object.keys(value))out[k]=await expand(value[k]);return out;}return value;};
 const retainedWrapper=await read(m.retained_native45.input_map),r=JSON.parse(retainedWrapper.raw);
 need(r.schema==="P196_NATIVE45_ADOPTER_INPUT_MAP_V1"&&r.input_schema===m.retained_native45.input_schema&&H.equal(r.source,m.retained_native45.source)&&H.equal(r.bindings,m.retained_native45.bindings),"whole exact retained45 map");
 need(r.retained_native43&&r.documents,"complete retained nested input description");
 const retainedSpec={schema:r.input_schema,documents:r.documents,retained_native43:r.retained_native43};
 return{schema:m.input_schema,documents:await expand(m.documents),retained_native45:await expand(retainedSpec)};
}

async function hydrateNative47AdopterInput(mapWrapper,readPinned,H){
 const need=(v,n)=>{if(!v)throw Error("Native47 immutable hydration: "+n);};
 need(mapWrapper&&typeof mapWrapper.raw==="string"&&H.equal(H.textPin(mapWrapper.raw),mapWrapper.pin),"complete current input map");
 const m=JSON.parse(mapWrapper.raw);
 need(m.schema==="P196_NATIVE47_ADOPTER_INPUT_MAP_V1"&&m.input_schema==="P196_FINITE196_NATIVE47_ADOPTION_BUILDER_INPUT_V1","current input map schema");
 const memo=new Map();
 const read=async pin=>{const key=pin.git_blob+":"+pin.bytes+":"+pin.sha256;if(memo.has(key))return memo.get(key);const w=await readPinned(pin);need(w&&typeof w.raw==="string"&&H.equal(w.pin,pin)&&H.equal(H.textPin(w.raw),pin),"whole exact document "+pin.git_blob);const out={pin,raw:w.raw};memo.set(key,out);return out;};
 const retainedWrapper=await read(m.retained_native46.input_map),r=JSON.parse(retainedWrapper.raw);
 need(r.schema==="P196_NATIVE46_ADOPTER_INPUT_MAP_V1"&&r.input_schema===m.retained_native46.input_schema&&H.equal(r.source,m.retained_native46.source)&&H.equal(r.bindings,m.retained_native46.bindings),"whole exact retained46 map");
 const documents={};for(const k of Object.keys(m.documents))documents[k]=await read(m.documents[k]);
 const retained_native46=await hydrateNative46AdopterInput(retainedWrapper,read,H);
 return{schema:m.input_schema,documents,retained_native46};
}
