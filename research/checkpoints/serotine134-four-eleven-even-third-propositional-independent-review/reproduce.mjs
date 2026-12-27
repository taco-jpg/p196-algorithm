import {readFile} from "node:fs/promises";
const read=p=>readFile(new URL(p,import.meta.url),"utf8");
const utility=await read("evidence_utilities.js"),U=Function(utility+";return makeEvidenceUtilities();")(),G=Function(utility+";return defsGitBlob;")();
const P=Function(await read("LEAN_TEXT.js")+";return {declarations,explicitArguments,auditExamples};")();
const H=t=>{const b=U.utf8encode(t);return {bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const M=JSON.parse(await read("REVIEW_INPUTS_MANIFEST.json")),parts=[];
for(const p of M.parts){const t=await read(p.path),{path,...pin}=p;if(!eq(H(t),pin))throw Error("Part mismatch: "+path);parts.push(t);}
const joined=parts.join("");if(!eq(H(joined),M.whole))throw Error("Whole input mismatch");
const I=JSON.parse(joined),R=JSON.parse(await read("COMBINED_REVIEW.json"));
const current=Function(await read("review_source.js")+";return reviewFourEvenPropositional;")()(I,U,G,P);
const contract=Function(await read("check_report.js")+";return checkFourEvenPropositionalReport;")()(R,I,U,G,P);
const author=Function(I.author.checker+";return checkPropositionalRepair;")()(JSON.parse(I.author.input_text),H,P);
if(!eq(current,JSON.parse(await read("REVIEW_CHECKS.json")))||!eq(contract,JSON.parse(await read("REPORT_CONTRACT_CHECKS.json")))||!eq(author,I.author.checks))throw Error("Exact result mismatch");
if(current.checks_failed||contract.checks_failed||author.checks_failed)throw Error("Check blocker");
process.stdout.write(JSON.stringify({current,contract,author_static_attributed:{checks_passed:author.checks_passed,checks_failed:author.checks_failed}},null,2)+"\n");
