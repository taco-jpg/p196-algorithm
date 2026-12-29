"use strict";
const fs=require("fs"),path=require("path"),{check}=require("./check_source.cjs");
const refs=JSON.parse(fs.readFileSync(path.join(__dirname,"INPUT_REFERENCES.json"),"utf8"));
const M=JSON.parse(fs.readFileSync(path.join(__dirname,"ACTUAL_METADATA.json"),"utf8"));
const root=process.argv[2];if(!root)throw Error("Supply an ordinary-input directory containing <key>.txt files for every immutable INPUT_REFERENCES row.");
const files={},pins={};for(const r of refs){files[r.key]=fs.readFileSync(path.join(root,r.key+".txt"),"utf8");pins[r.key]={bytes:r.bytes,sha256:r.sha256,git_blob:r.actual_git_blob||r.git_blob};}
for(const [key,span]of Object.entries(M.derived_spans)){files[key]=files[span.source_key].slice(span.start_utf16,span.start_utf16+span.length_utf16);pins[key]=span.pin;}
const result=check({...M,files,pins});process.stdout.write(JSON.stringify(result,null,2)+"\n");if(result.checks_failed)process.exitCode=1;
