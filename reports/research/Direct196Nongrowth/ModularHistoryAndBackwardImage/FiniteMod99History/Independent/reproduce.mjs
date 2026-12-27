import fs from "node:fs";
import crypto from "node:crypto";
const [inputPath="INPUTS.json",programPath="review_finite_history.js",expectedPath="REPORT.json",outputPath="REPLAY.json"] = process.argv.slice(2);
function pin(raw) {
  const bytes=Buffer.from(raw,"utf8");
  return {bytes:bytes.length,sha256:crypto.createHash("sha256").update(bytes).digest("hex"),
    git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+bytes.length+"\0")).update(bytes).digest("hex")};
}
const inputRaw=fs.readFileSync(inputPath,"utf8"), programRaw=fs.readFileSync(programPath,"utf8");
const expected=fs.readFileSync(expectedPath,"utf8");
const fixed={"input":{"bytes":402728,"sha256":"a3ffb9b145b706667beee98a1e44ffcc73a6c238be8394c94c0b2bcaed9d9070","git_blob":"f494f2ce03e32e29be81535c0c21076352f6872a"},"program":{"bytes":33236,"sha256":"3ed45b4ca08fa68e1a1bfcdba23f4ff2bb1fc873752ca1d6691461dcb17a01ac","git_blob":"a1910a6f8248a30a8514399d17e46be1f3807eef"},"report":{"bytes":259167,"sha256":"2797a731527ea74e950871163580671596a1c0fafd2599249303e168f4175f6f","git_blob":"735c78778a26da74cbac22ada48c74e20b139d71"}};
for(const [name,raw] of [["input",inputRaw],["program",programRaw],["report",expected]]) {
  if(JSON.stringify(pin(raw))!==JSON.stringify(fixed[name]))throw Error(name+" identity mismatch");
}
const review=new Function(programRaw+"\nreturn reviewFiniteHistory;")();
const actual=review(JSON.parse(inputRaw)).report;
if(actual!==expected)throw Error("Whole independent report differs");
fs.writeFileSync(outputPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:"EXACT",checks:r.checks_passed,findings:r.findings_count,report:pin(actual),native:0,graph_search:0})+"\n");
