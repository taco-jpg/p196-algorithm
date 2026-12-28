"use strict";
const {H}=require("./hash_runtime.cjs");
module.exports=function assemble(manifest,parts){
 if(manifest.schema!=="p196-next-seven-return-frontier-author-input-manifest-v1")throw Error("Manifest schema");
 const fragments=[];
 for(const [index,row]of manifest.parts.entries()){const text=parts[row.path];if(typeof text!=="string")throw Error("Missing complete input part");const actual=H(text);if(["bytes","sha256","git_blob"].some(k=>actual[k]!==row[k]))throw Error("Part pin "+row.path);const parsed=JSON.parse(text);if(parsed.part_index!==index||typeof parsed.payload!=="string")throw Error("Part shape");fragments.push(parsed.payload);}
 const text=fragments.join(""),actual=H(text);if(["bytes","sha256","git_blob"].some(k=>actual[k]!==manifest.assembled_input[k]))throw Error("Assembled complete input identity");
 const input=JSON.parse(text);if(input.references.length!==manifest.reference_count)throw Error("Whole reference count");return input;
};
