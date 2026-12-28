function runReturnedReview(bundle){
 const allowed=["hash_runtime.js","check_source.js","check_report_contract.js","run_reproduction.js"],modules={};
 function required(name){
  const clean=name.startsWith("./")?name.slice(2):name;
  if(!allowed.includes(clean))throw Error("Unsupported returned dependency "+name);
  if(modules[clean])return modules[clean].exports;
  if(typeof bundle.scripts[clean]!=="string")throw Error("Missing returned script "+clean);
  const module={exports:{}};modules[clean]=module;
  Function("require","module","exports",bundle.scripts[clean])(required,module,module.exports);
  return module.exports;
 }
 return required("./run_reproduction.js").runReviewReproducer(bundle.manifest,bundle.files,bundle.report);
}
if(typeof module!=="undefined")module.exports={runReturnedReview};
