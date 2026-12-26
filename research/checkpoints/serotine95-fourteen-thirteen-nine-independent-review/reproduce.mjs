import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const dir=path.dirname(fileURLToPath(import.meta.url)),read=n=>fs.readFileSync(path.join(dir,n),"utf8"),h=read("evidence_utilities.js");
const U=new Function(h+"\nreturn makeEvidenceUtilities;")()(),G=new Function(h+"\nreturn defsGitBlob;")();
const result=new Function(read("review_source_api.js")+"\nreturn reviewFourteenThirteenNine;")()(JSON.parse(read("REVIEW_INPUTS.json")),U,G);
if(result.checks_failed||JSON.stringify(result)!==JSON.stringify(JSON.parse(read("COMBINED_REVIEW.json"))))throw Error("Review reproduction failed");
console.log(JSON.stringify({status:result.status,checks_passed:result.checks_passed,checks_failed:result.checks_failed}));
