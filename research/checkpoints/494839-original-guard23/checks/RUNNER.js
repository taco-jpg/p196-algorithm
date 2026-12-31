async function runGuard23StaticInputs(references,readText,H,checker){
 const cache=new Map();
 async function text(pin){if(!cache.has(pin.git_blob)){const raw=await readText(pin);if(!H.equal(H.textPin(raw),pin))throw Error("input identity "+pin.git_blob);cache.set(pin.git_blob,raw);}return cache.get(pin.git_blob);}
 const x={};
 for(const [key,row] of Object.entries(references.inputs)){let raw=await text(row.pin);if(row.slice_from){const start=raw.indexOf(row.slice_from);if(start<0)throw Error("input extent "+key);raw=raw.slice(start);}x[key]=row.format==="JSON"?JSON.parse(raw):raw;}
 x.copyPreserved=references.copyPreserved;
 x.priorSources=[];
 for(const row of references.priorSources)x.priorSources.push({...row,raw:await text(row.source)});
 for(const [key,pins] of Object.entries(references.arrays)){x[key]=[];for(const pin of pins)x[key].push(JSON.parse(await text(pin)));}
 return checker(x,H);
}
