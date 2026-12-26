import fs from "node:fs";
const read=p=>fs.readFileSync(new URL(p,import.meta.url),"utf8");
const U=new Function(read("evidence_utilities.js")+"\nreturn makeEvidenceUtilities;")()();
const G=new Function(read("evidence_utilities.js")+"\nreturn defsGitBlob;")();
const D=new Function(read("lean_declarations.js")+"\nreturn declarations;")();
const r=new Function(read("check_source.js")+"\nreturn checkSource;")()(JSON.parse(read("AUTHOR_INPUTS.json")),U,G,D);
if(JSON.stringify(r)!==JSON.stringify(JSON.parse(read("AUTHOR_CHECKS.json"))))throw Error("Different result");
console.log(JSON.stringify({pass:r.checks_passed,fail:r.checks_failed}));
