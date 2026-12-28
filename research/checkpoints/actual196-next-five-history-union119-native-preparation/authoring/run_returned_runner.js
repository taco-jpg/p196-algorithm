"use strict";
function runReturned(checkerSource,hashSource,input){
  const H=Function(hashSource+"\n;return H;")();
  const checked=Function("module",checkerSource+"\n;return module.exports;")({exports:{}});
  if(typeof checked.run!=="function")throw Error("Missing exported author checker");
  return checked.run(input,H);
}
module.exports={runReturned};
