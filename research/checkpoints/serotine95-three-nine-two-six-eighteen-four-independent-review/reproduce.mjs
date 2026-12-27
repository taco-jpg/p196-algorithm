import fs from "node:fs";
const read=n=>fs.readFileSync(new URL(n,import.meta.url),"utf8");
const U=new Function(read("evidence_utilities.js")+"\nreturn makeEvidenceUtilities;")()();
const G=new Function(read("evidence_utilities.js")+"\nreturn defsGitBlob;")();
const P=new Function(read("LEAN_TEXT.js")+";return {declarations,explicitArguments,auditExamples};")();
const pin=t=>{const b=U.utf8encode(t);return {bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)}};
const manifest=JSON.parse(read("INPUTS_MANIFEST.json"));
let whole="";for(const p of manifest.parts){const t=read(p.path),q=pin(t);if(["bytes","sha256","git_blob"].some(k=>q[k]!==p[k]))throw Error("Input part pin");whole+=t;}
if(JSON.stringify(pin(whole))!==JSON.stringify(manifest.whole))throw Error("Whole input pin");
const R=JSON.parse(whole),M=JSON.parse(read("COMBINED_REVIEW.json"));
const V=new Function(read("review_source.js")+";return reviewResidual392;")()(R,U,G,P);
if(V.checks_failed||JSON.stringify(V.checks)!==JSON.stringify(M.checks))throw Error("Independent source checks differ");
const C=new Function(read("review_report.js")+";return checkResidualReport;")()(R,V,M);
if(C.checks_failed||JSON.stringify(C.checks)!==JSON.stringify(M.contract_and_publication_checks))throw Error("Report contract differs");
console.log(JSON.stringify({source_checks:V.checks_passed,report_checks:C.checks_passed,failed:0,native_acceptance:false,original196_status:"UNDECIDED"}));
