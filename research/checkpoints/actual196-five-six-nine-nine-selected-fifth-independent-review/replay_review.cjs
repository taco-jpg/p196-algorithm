"use strict";
const fs=require("node:fs"),path=require("node:path");
const {H}=require("./evidence_utils.cjs"),{review}=require("./verify_source.js");
const refs=JSON.parse(fs.readFileSync(path.join(__dirname,"INPUT_REFERENCES.json"),"utf8"));
const dir=process.argv[2];if(!dir)throw Error("Provide a directory containing the exact input files named in INPUT_REFERENCES.json");
const values={};for(const [key,r] of Object.entries(refs.inputs)){const text=fs.readFileSync(path.join(dir,r.file),"utf8");const actual=H(text);for(const k of ["bytes","sha256","git_blob"])if(actual[k]!==r.pin[k])throw Error("Input pin mismatch: "+key);values[key]=r.json?JSON.parse(text):text;}
const input={candidate:{source:values.source,audit:values.audit,api:values.api,closure:values.closure,preparation:values.preparation},known_accepted:values.known_accepted,original_m267:values.original_m267,original_cp162:values.original_cp162,original_low_growing_text:values.original_low_growing_text};
const result=review(input,H);process.stdout.write(JSON.stringify(result,null,2)+"\n");process.exitCode=result.failed?1:0;
