"use strict";
const fs = require("fs");
const path = require("path");
const base = path.resolve(process.argv[2] || __dirname);
const index = JSON.parse(fs.readFileSync(path.join(base,"AUTHOR_INPUTS.json"),"utf8"));
const I = Object.fromEntries(Object.entries(index.input_parts).map(([k,d]) => [
  k, { body: fs.readFileSync(path.join(base,d.path),"utf8"),
       pin: { bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob } }
]));
const H = new Function(I.hash_utility.body)();
const code = fs.readFileSync(path.join(base,index.checker.path),"utf8");
const actualPin = H.pin(code);
if (actualPin.git_blob !== index.checker.git_blob ||
    actualPin.sha256 !== index.checker.sha256 ||
    actualPin.bytes !== index.checker.bytes) throw Error("checker identity mismatch");
const result = new Function("return "+code)()(I);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if (result.failed !== 0) process.exitCode = 1;
