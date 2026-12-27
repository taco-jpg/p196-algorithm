import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
const dir=process.argv[2]||".";
const raw=fs.readFileSync(path.join(dir,"AUTHOR_INPUTS.json"),"utf8");
const checker=fs.readFileSync(path.join(dir,"AUTHOR_CHECKER.js"),"utf8");
const input=JSON.parse(raw);
const result=new Function(checker)()(input);
const output=JSON.stringify(result,null,2)+"\n";
const expected=fs.readFileSync(path.join(dir,"AUTHOR_REPORT.json"),"utf8");
if(output!==expected)throw new Error("Complete author output differs");
const build=new Function(input.builder+";return buildFourNG;")();
const parser=new Function(input.parser+";return {declaration,firstConj,compact,argumentsOf};")();
const rebuilt=build(parser,input.build_inputs);
for(const [name,body]of[["ActualElevenOlderThirdFourNongrowingHistory.lean.txt",rebuilt.source],["ImportedAudit.lean.txt",rebuilt.audit]]){
 if(fs.readFileSync(path.join(dir,name),"utf8")!==body)throw new Error(name+" differs");
}
console.log(JSON.stringify({status:result.status,passed:result.passed,findings:result.findings.length,sha256:crypto.createHash("sha256").update(output).digest("hex"),native:0}));
