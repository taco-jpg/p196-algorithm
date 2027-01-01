return function reproduceNative144145(H,SOURCEraw,mode){
"use strict";
const S=JSON.parse(SOURCEraw),raw={};
if(S.schema!=="p196.Native144-145.original-status.SOURCE.v1")throw Error("SCHEMA");
for(const r of S.records){if(raw[r.role]!==undefined)throw Error("DUPLICATE_ROLE");const p=H.pin(r.complete_utf8);if(JSON.stringify(p)!==JSON.stringify(r.pin))throw Error("WHOLE_ROLE:"+r.role);raw[r.role]=r.complete_utf8;}
const inputs=Object.fromEntries(S.input_roles.map(r=>[r,raw[r]]));
const result=new Function(raw["checker.js"])()(H,inputs,mode==="table"?"table":"report"),want=mode==="table"?S.expected_table:S.expected_result;
if(JSON.stringify(H.pin(result))!==JSON.stringify(want))throw Error("EXACT_REPLAY");
if(mode==="table")return result;if(mode!=="check"&&mode!=="report"&&mode!==undefined)throw Error("MODE");return result;
};
