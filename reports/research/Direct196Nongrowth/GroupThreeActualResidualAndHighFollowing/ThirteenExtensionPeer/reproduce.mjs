import fs from "node:fs";
import crypto from "node:crypto";
const expected={
  "input": {
    "bytes": 748000,
    "sha256": "efa97efdc37db3c54d7034fa96b75c012644b8847b65d7cdc08c34cecf3b0c6c",
    "git_blob": "b562c992488bfdff9883493e60a3dbe552e3b414"
  },
  "checker": {
    "bytes": 28364,
    "sha256": "802304051734608177f48a64f9ffd807b32b8827cef3563a3221446ea4a3e628",
    "git_blob": "6c4e9aed24791b5580ca872999a07f7fe251faa2"
  },
  "report": {
    "bytes": 309174,
    "sha256": "b0b3d294f9bb7a2c4b9bb175333b37e9a4e6cab85f54ce78730db7f8ab86f64c",
    "git_blob": "cbd7b98c26cbe56bab232f4d851062a551769d0e"
  }
};
const [inputPath,checkerPath,reportPath,outputPath]=process.argv.slice(2);
if(!inputPath||!checkerPath||!reportPath||!outputPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_seven_thirteen_two_guards.js REPORT.json REPLAY.json");
const pin=raw=>{const b=Buffer.from(raw,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};};
const requirePin=(k,raw)=>{if(JSON.stringify(pin(raw))!==JSON.stringify(expected[k]))throw Error("Identity mismatch: "+k);};
const input=fs.readFileSync(inputPath,"utf8"),checker=fs.readFileSync(checkerPath,"utf8"),sealed=fs.readFileSync(reportPath,"utf8");
requirePin("input",input);requirePin("checker",checker);requirePin("report",sealed);
const actual=new Function(checker+"\nreturn reviewSevenThirteenTwoGuards;")()(input);
requirePin("report",actual);if(actual!==sealed)throw Error("Whole report mismatch");
fs.writeFileSync(outputPath,actual,"utf8");
console.log(JSON.stringify({status:"PASS_WHOLE_REPORT_EXACT",report:pin(actual),native:0}));
