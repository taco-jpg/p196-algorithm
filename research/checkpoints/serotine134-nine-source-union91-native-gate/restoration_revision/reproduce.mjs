import { readFileSync } from "node:fs";
const readText=name=>readFileSync(new URL(name,import.meta.url),"utf8");
const utility=readText("evidence_utils.js");
const U=Function(utility+";return makeEvidenceUtilities();")();
const G=Function(utility+";return defsGitBlob;")();
const H=text=>{const bytes=U.utf8encode(text);return {bytes:bytes.length,sha256:U.sha256(bytes),git_blob:G(bytes,U)};};
const result=Function("readText","H",readText("reproduce.js")+";return reproduceRepair(readText,H);")(readText,H);
console.log(JSON.stringify(result,null,2));
if(result.checks_failed!==0)throw Error("Author checks failed");
