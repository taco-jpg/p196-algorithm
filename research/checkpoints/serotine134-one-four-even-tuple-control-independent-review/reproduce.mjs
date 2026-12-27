import {readFileSync} from "node:fs";
const read=p=>readFileSync(new URL(p,import.meta.url),"utf8");
const utility=read("evidence_utils.js"),U=Function(utility+";return makeEvidenceUtilities();")(),G=Function(utility+";return defsGitBlob;")();
const H=t=>{const b=U.utf8encode(t);return {bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};};
const M=JSON.parse(read("INPUT_MANIFEST.json"));let raw="";
for(const e of M.parts){const b=read(e.path);if(!["bytes","sha256","git_blob"].every(k=>H(b)[k]===e[k]))throw Error("part "+e.path);raw+=b;}
if(!["bytes","sha256","git_blob"].every(k=>H(raw)[k]===M.input[k]))throw Error("whole input");
for(const [name,pin]of Object.entries(M.programs)){if(!["bytes","sha256","git_blob"].every(k=>H(read(name))[k]===pin[k]))throw Error("program "+name);}
const P=JSON.parse(raw),L=Function(read("declarations.js")+";return {declarations,explicitArguments,auditExamples};")(),PY=Function(read("python_regions.js")+";return pythonRegions;")();
const result=Function(read("review_control.js")+";return reviewTupleControl;")()(P,H,L,PY);
if(JSON.stringify(result)!==JSON.stringify(JSON.parse(read("CHECKS.json"))))throw Error("independent checks");
const report=JSON.parse(read("COMBINED_REVIEW.json")),contract=Function(read("review_contract.js")+";return checkReviewContract;")()(report,P,H);
if(JSON.stringify(contract)!==JSON.stringify(JSON.parse(read("CONTRACT_CHECKS.json"))))throw Error("report contract");
if(result.checks_failed||contract.checks_failed)throw Error("failed checks");
console.log(JSON.stringify({status:"PASS_NARROW_INDEPENDENT_CONTROL",checks_passed:result.checks_passed,contract_checks_passed:contract.checks_passed,checks_failed:0,python_executed:false,native_executed:false,original_endpoint_requests:0}));
