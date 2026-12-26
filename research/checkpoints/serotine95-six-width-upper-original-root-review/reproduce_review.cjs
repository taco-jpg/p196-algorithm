const fs=require("node:fs"),path=require("node:path");
const read=p=>fs.readFileSync(path.join(__dirname,p),"utf8");
const manifest=JSON.parse(read("INPUT_MANIFEST.json"));
const utilitySource=read("evidence_utilities.js");
const U=new Function(utilitySource+"\nreturn makeEvidenceUtilities;")()();
const G=new Function(utilitySource+"\nreturn defsGitBlob;")();
const P=new Function(read("python_region_parser.js")+"\nreturn pythonRegions;")();
let input="";for(const part of manifest.parts){const s=read(part.path),b=U.utf8encode(s);if(b.length!==part.bytes||U.sha256(b)!==part.sha256||G(b,U)!==part.git_blob)throw Error("Input part mismatch: "+part.path);input+=s;}
if(U.utf8encode(input).length!==manifest.bytes||U.sha256(U.utf8encode(input))!==manifest.sha256)throw Error("Complete input mismatch");
const review=new Function(read("review_current_six_archive.js")+"\nreturn reviewCurrentSixArchive;")()(JSON.parse(input),U,G,P);
if(JSON.stringify(review)!==JSON.stringify(JSON.parse(read("COMBINED_REVIEW.json"))))throw Error("Review reproduction mismatch");
process.stdout.write(JSON.stringify({status:review.status,checks_passed:review.checks_passed,checks_failed:review.checks_failed})+"\n");
