import fs from "node:fs";
const read=p=>fs.readFileSync(new URL(p,import.meta.url),"utf8");
const m=JSON.parse(read("INPUT_MANIFEST.json")),i=JSON.parse(m.parts.map(x=>read(x.path)).join(""));
const U=new Function(read("evidence_utilities.js")+"\nreturn makeEvidenceUtilities;")()();
const G=new Function(read("evidence_utilities.js")+"\nreturn defsGitBlob;")();
const P=new Function(read("python_regions.js")+"\nreturn pythonRegions;")();
const r=new Function(read("verify_controls.js")+"\nreturn reviewNextFour;")()(i,U,G,P);
if(JSON.stringify(r)!==JSON.stringify(JSON.parse(read("ROOT_CONTROL_REVIEW.json"))))throw Error("Review differs");
console.log(JSON.stringify({status:r.status,pass:r.checks_passed,fail:r.checks_failed}));
