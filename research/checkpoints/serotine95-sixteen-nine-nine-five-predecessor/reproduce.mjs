import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const dir=path.dirname(fileURLToPath(import.meta.url)),read=n=>fs.readFileSync(path.join(dir,n),"utf8"),h=read("evidence_utilities.js");
const U=new Function(h+"\nreturn makeEvidenceUtilities;")()(),G=new Function(h+"\nreturn defsGitBlob;")();
const result=new Function(read("verify_source.js")+"\nreturn verifySixteenNineNineSource;")()(JSON.parse(read("AUTHOR_INPUTS.json")),U,G);
if(result.fail.length||JSON.stringify(result)!==JSON.stringify(JSON.parse(read("AUTHOR_CHECKS.json"))))throw Error("Source check reproduction failed");
console.log(JSON.stringify({status:result.status,passed:result.pass,failed:result.fail.length}));
