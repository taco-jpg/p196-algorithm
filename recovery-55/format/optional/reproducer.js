return function(H,SOURCEraw,externalByRole,mode){
"use strict";
if(externalByRole===undefined)externalByRole={};
if(mode===undefined)mode="check";
if(mode!=="check"||Object.keys(externalByRole).length)throw Error("EXACT_INLINE_CHECK_MODE");
const S=JSON.parse(SOURCEraw),role=S.records.find(r=>r.role==="checker.js");
if(!role||typeof role.complete_utf8!=="string")throw Error("WHOLE_CHECKER");
const p=H.pin(role.complete_utf8);for(const k of ["bytes","git_blob","sha256"])if(p[k]!==role.identity[k])throw Error("CHECKER_PIN");
return new Function(role.complete_utf8)()(H,SOURCEraw);
};