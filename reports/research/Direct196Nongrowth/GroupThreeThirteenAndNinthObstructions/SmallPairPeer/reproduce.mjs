import fs from "node:fs";
import crypto from "node:crypto";
const expected={
  "input": {
    "bytes": 824124,
    "sha256": "716f7bd4448e1d3c0f1ffa2782c149c9a560e935e7271f75ae16f819ae199f5c",
    "git_blob": "59f92368d7e6a2f868eff162760fe904ae77e0b3"
  },
  "checker": {
    "bytes": 34446,
    "sha256": "2bf6bace4da60d8544aa19375b7499eddc8c0caa0fd7a42659cc9429b7bfc8a9",
    "git_blob": "4a232f704e4a5d631756d684e3920b6acbe1dce6"
  },
  "report": {
    "bytes": 227903,
    "sha256": "ebb9fd1ee4bd9c6e71bac20b2fed5215e2cae5b5516603889294ee00cd7bab73",
    "git_blob": "08c0adbb6094dffbb03bfbb3546f8b8feaf30ca1"
  }
};
const [inputPath,checkerPath,reportPath,outputPath]=process.argv.slice(2);
if(!inputPath||!checkerPath||!reportPath||!outputPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_small_seventh_pair.js REPORT.json REPLAY.json");
const pin=raw=>{const b=Buffer.from(raw,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};};
const requirePin=(k,raw)=>{if(JSON.stringify(pin(raw))!==JSON.stringify(expected[k]))throw Error("Identity mismatch: "+k);};
const input=fs.readFileSync(inputPath,"utf8"),checker=fs.readFileSync(checkerPath,"utf8"),sealed=fs.readFileSync(reportPath,"utf8");
requirePin("input",input);requirePin("checker",checker);requirePin("report",sealed);
const actual=new Function(checker+"\nreturn reviewSmallSeventhPair;")()(input);
requirePin("report",actual);if(actual!==sealed)throw Error("Whole report mismatch");
fs.writeFileSync(outputPath,actual,"utf8");
console.log(JSON.stringify({status:"PASS_WHOLE_REPORT_EXACT",report:pin(actual),native:0}));
