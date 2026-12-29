return function assemble(H,records){
 if(!Array.isArray(records))throw Error("Complete record array required");
 const map=new Map(),byPath=new Map();
 for(const r of records){
  if(typeof r.complete_utf8!=="string")continue;
  const pin=H.pin(r.complete_utf8);
  if(!r.identity||["git_blob","bytes","sha256"].some(k=>r.identity[k]!==pin[k]))throw Error("Whole record identity differs: "+r.path);
  if(map.has(pin.git_blob)&&map.get(pin.git_blob)!==r.complete_utf8)throw Error("Conflicting complete record");
  map.set(pin.git_blob,r.complete_utf8);byPath.set(r.path,r.complete_utf8);
 }
 function inputs(path){
  if(!byPath.has(path))throw Error("Missing complete input descriptor: "+path);
  const d=JSON.parse(byPath.get(path)),out={};
  for(const [name,pin]of Object.entries(d.inputs)){
   if(!map.has(pin.git_blob))throw Error("Missing exact required input: "+name+" / "+pin.git_blob);
   const raw=map.get(pin.git_blob),actual=H.pin(raw);
   if(["git_blob","bytes","sha256"].some(k=>actual[k]!==pin[k]))throw Error("Input tuple differs: "+name);
   out[name]=raw;
  }
  return out;
 }
 return{builder:inputs("reproduction/builder-inputs.json"),selector_binder:inputs("reproduction/selector-binder-inputs.json"),checker:inputs("reproduction/checker-inputs.json")};
};