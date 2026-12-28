"use strict";
function runReturned(checkerSource,hashSource,input){
  const H=Function(hashSource+"\n;return H;")(),m={exports:{}};
  Function("module","exports",checkerSource)(m,m.exports);
  return m.exports.checkRepair(input.manifest,input.files,H);
}
module.exports={runReturned};
