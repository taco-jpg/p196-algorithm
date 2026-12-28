function runReturnedNative122(bundle){
 const allowed=["hash_runtime.js","check_current_source.js","run_reproduction.js"],modules={};
 function required(name){
  const clean=name.startsWith("./")?name.slice(2):name;
  if(!allowed.includes(clean))throw Error("Unsupported returned dependency "+name);
  if(modules[clean])return modules[clean].exports;
  const content=bundle.scripts[clean];if(typeof content!=="string")throw Error("Missing complete returned script "+clean);
  const module={exports:{}};modules[clean]=module;
  Function("require","module","exports",content)(required,module,module.exports);
  return module.exports;
 }
 return required("./run_reproduction.js").runNative122Reproducer(bundle.manifest,bundle.files);
}
if(typeof module!=="undefined")module.exports={runReturnedNative122};
