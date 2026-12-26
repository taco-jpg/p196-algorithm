import fs from "node:fs";
const read=n=>fs.readFileSync(new URL(n,import.meta.url),"utf8");
const U=new Function(read("evidence_utilities.js")+"\nreturn makeEvidenceUtilities;")()();
const G=new Function(read("evidence_utilities.js")+"\nreturn defsGitBlob;")();
const decl=new Function(read("lean_declarations.js")+"\nreturn declarations;")();
const check=new Function(read("review_source.js")+"\nreturn reviewTenComposition;")();
const r=check(JSON.parse(read("REVIEW_INPUTS.json")),U,G,decl);
if(JSON.stringify(r)!==JSON.stringify(JSON.parse(read("COMBINED_REVIEW.json"))))throw Error("Review differs");
console.log(JSON.stringify({status:r.status,pass:r.checks_passed,fail:r.checks_failed}));
