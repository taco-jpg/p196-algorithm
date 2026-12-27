import fs from "node:fs";
import crypto from "node:crypto";
const expected={
  "input": {
    "bytes": 1068012,
    "sha256": "d0f25b590f9d15208b1fc7c70a394b140f22303a250fad63146957b7c06280b1",
    "git_blob": "17a61cec111550bf72865b7320b128523c5e52a9"
  },
  "checker": {
    "bytes": 45721,
    "sha256": "ae60739e24f799db1dcb7ce71fd3912b316666a60012e6eb6cf18f6f28468de6",
    "git_blob": "71357ae71b85a89f965307fd0af810a0aa91cb34"
  },
  "report": {
    "bytes": 415993,
    "sha256": "14c9b82052ac947b4375d50092f04f816bae729c601ec7fc36023e4f34eea1d5",
    "git_blob": "2fc9d21bf76733a45aca37ef9929f5baf21ee5a8"
  }
};

const [inputPath,checkerPath,reportPath,outputPath]=process.argv.slice(2);
if(!inputPath||!checkerPath||!reportPath||!outputPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_matched_actual.js REPORT.json REPLAY.json");
const pin=raw=>{const b=Buffer.from(raw,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};};
const requirePin=(k,raw)=>{if(JSON.stringify(pin(raw))!==JSON.stringify(expected[k]))throw Error("Identity mismatch: "+k);};
const input=fs.readFileSync(inputPath,"utf8"),checker=fs.readFileSync(checkerPath,"utf8"),sealed=fs.readFileSync(reportPath,"utf8");
requirePin("input",input);requirePin("checker",checker);requirePin("report",sealed);
const actual=JSON.stringify(new Function(checker+"\nreturn reviewMatchedActual;")()(JSON.parse(input)),null,2)+"\n";
requirePin("report",actual);if(actual!==sealed)throw Error("Whole report mismatch");
fs.writeFileSync(outputPath,actual,"utf8");
console.log(JSON.stringify({status:"PASS_WHOLE_REPORT_EXACT",report:pin(actual),native:0}));
