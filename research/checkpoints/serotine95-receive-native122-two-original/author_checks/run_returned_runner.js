function runReturnedReceiver(bundle){
 const allowed=["hash_runtime.js","check_source.js","run_reproduction.js"],cache={};
 function required(name){
  const key=name.startsWith("./")?name.slice(2):name;
  if(!allowed.includes(key))throw Error("Unsupported returned dependency "+name);
  if(cache[key])return cache[key].exports;
  if(typeof bundle.scripts[key]!=="string")throw Error("Missing complete returned script "+key);
  const module={exports:{}};cache[key]=module;
  Function("require","module","exports",bundle.scripts[key])(required,module,module.exports);
  return module.exports;
 }
 return required("./run_reproduction.js").runReceiverReproduction(bundle.manifest,bundle.files);
}
if(typeof module!=="undefined")module.exports={runReturnedReceiver};
