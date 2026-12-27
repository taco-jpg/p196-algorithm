import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const root=path.dirname(fileURLToPath(import.meta.url)),read=p=>fs.readFileSync(path.join(root,p),"utf8");
const c=read("evidence_utilities.js"),U=new Function(c+";return makeEvidenceUtilities;")()(),G=new Function(c+";return defsGitBlob;")(),P=new Function(read("LEAN_TEXT.js")+";return {declarations,explicitArguments,auditExamples};")();
const M=JSON.parse(read("AUTHOR_INPUTS_MANIFEST.json")),verify=(t,p)=>{const b=U.utf8encode(t);if(b.length!==p.bytes||U.sha256(b)!==p.sha256||G(b,U)!==p.git_blob)throw Error("pin mismatch");};
const input=M.parts.map(p=>{const t=read(p.path);verify(t,p);return t;}).join("");verify(input,M.input);verify(read("check_source.js"),M.checker);verify(c,M.utility);verify(read("LEAN_TEXT.js"),M.parser);
const R=new Function(read("check_source.js")+";return checkSixThirteenNine;")()(JSON.parse(input),U,G,P);if(JSON.stringify(R)!==JSON.stringify(JSON.parse(read("AUTHOR_CHECKS.json"))))throw Error("result mismatch");if(R.checks_failed)throw Error("blocked");console.log(JSON.stringify({checks_passed:R.checks_passed,checks_failed:0,native_acceptance:false,scalar_diagnostics:0}));
