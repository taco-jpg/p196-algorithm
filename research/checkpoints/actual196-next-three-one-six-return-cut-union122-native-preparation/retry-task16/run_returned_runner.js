function runReturnedRetry(bundle){
 const allowed=["hash_runtime.js","check_current_source.js","run_reproduction.js"],loaded={};
 function required(name){
  const key=name.startsWith("./")?name.slice(2):name;
  if(!allowed.includes(key))throw Error("Unsupported returned dependency "+name);
  if(loaded[key])return loaded[key].exports;
  if(typeof bundle.scripts[key]!=="string")throw Error("Missing complete returned script "+key);
  const module={exports:{}};loaded[key]=module;
  Function("require","module","exports",bundle.scripts[key])(required,module,module.exports);
  return module.exports;
 }
 return required("./run_reproduction.js").runRetryReproducer(bundle.manifest,bundle.files);
}
if(typeof module!=="undefined")module.exports={runReturnedRetry};
