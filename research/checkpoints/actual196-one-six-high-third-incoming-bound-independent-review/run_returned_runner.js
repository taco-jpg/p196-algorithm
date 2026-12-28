"use strict";
function runReturnedOneSix(bundle){
 const allowed=["hash_runtime.js","check_source_review.js"],modules={};
 function required(name){
  const key=name.startsWith("./")?name.slice(2):name;
  if(!allowed.includes(key))throw Error("Unsupported returned dependency "+name);
  if(modules[key])return modules[key].exports;
  const body=bundle.scripts[key];if(typeof body!=="string")throw Error("Missing complete returned script "+key);
  const module={exports:{}};modules[key]=module;
  Function("require","module","exports",body)(required,module,module.exports);
  return module.exports;
 }
 return required("./check_source_review.js").reviewOneSix(bundle.manifest,bundle.files);
}
if(typeof module!=="undefined")module.exports={runReturnedOneSix};
