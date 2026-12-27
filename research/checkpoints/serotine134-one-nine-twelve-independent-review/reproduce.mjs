import {readFile} from "node:fs/promises";
const read = path => readFile(new URL(path, import.meta.url), "utf8");
const utility = await read("evidence_utilities.js");
const U = Function(utility + ";return makeEvidenceUtilities();")();
const G = Function(utility + ";return defsGitBlob;")();
const P = Function(await read("LEAN_TEXT.js") + ";return {declarations,explicitArguments,auditExamples};")();
const pin = text => { const bytes=U.utf8encode(text); return {bytes:bytes.length,sha256:U.sha256(bytes),git_blob:G(bytes,U)}; };
const assert = (ok,label) => { if(!ok) throw Error(label); };
const same = (a,b) => JSON.stringify(a)===JSON.stringify(b);
const M = JSON.parse(await read("REVIEW_INPUTS_MANIFEST.json"));
let inputText = "";
for (const part of M.parts) {
  const text = await read(part.path), actual=pin(text);
  assert(actual.bytes===part.bytes && actual.sha256===part.sha256 && actual.git_blob===part.git_blob,"input part "+part.path);
  inputText += text;
}
assert(same(pin(inputText),M.whole),"whole input");
const I=JSON.parse(inputText), R=JSON.parse(await read("COMBINED_REVIEW.json"));
const source=Function(await read("review_source.js")+";return reviewOneNineTwelve;")()(I,U,G,P);
assert(same(source,JSON.parse(await read("REVIEW_CHECKS.json"))),"independent source reproduction");
assert(source.checks_failed===0,"independent source blockers");
const contract=Function(await read("check_report.js")+";return checkOneNineTwelveReport;")()(R,I,source);
assert(same(contract,JSON.parse(await read("REPORT_CONTRACT_CHECKS.json"))),"report contract reproduction");
assert(contract.checks_failed===0,"report contract blockers");
const author=Function(I.author.checker+";return checkOneNineTwelve;")()(JSON.parse(I.author.input_text),U,G,P);
assert(same(author,I.author.checks),"separately attributed author reproduction");
const result={status:"PASS",independent:{passed:source.checks_passed,failed:source.checks_failed},contract:{passed:contract.checks_passed,failed:contract.checks_failed},author_separately_attributed:{passed:author.checks_passed,failed:author.checks_failed},input_pin:pin(inputText),native_acceptance:false,operations:I.operations,original196_status:"UNDECIDED"};
process.stdout.write(JSON.stringify(result,null,2)+"\n");
