import fs from "node:fs";
import crypto from "node:crypto";
const expected={
  "input": {
    "bytes": 349853,
    "sha256": "7a69714268e48985b16568f2c34bccca65c13f353a04be43e68a886277b879b8",
    "git_blob": "809e3c818d9a61371e608b3bb3eb54d7a77b8894"
  },
  "checker": {
    "bytes": 30962,
    "sha256": "77070e648ecd46fa43b123d03338b74ff3219306b902ac7d24ab5f145a84a3a4",
    "git_blob": "bc6c1307ffdadfbc1df323f5afda3d8ce35fa254"
  },
  "report": {
    "bytes": 43017,
    "sha256": "6e2538f5b446cd6f54d0cc8f74cf225f3b5c7e39ef78abebd5ff8d3c4a78c147",
    "git_blob": "9458876f5a6801f8623f983416335b4ade3f4430"
  }
};

const [inputPath,checkerPath,reportPath,outputPath]=process.argv.slice(2);
if(!inputPath||!checkerPath||!reportPath||!outputPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_matched_following.js REPORT.json REPLAY.json");
const pin=raw=>{const b=Buffer.from(raw,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};};
const requirePin=(k,raw)=>{if(JSON.stringify(pin(raw))!==JSON.stringify(expected[k]))throw Error("Identity mismatch: "+k);};
const input=fs.readFileSync(inputPath,"utf8"),checker=fs.readFileSync(checkerPath,"utf8"),sealed=fs.readFileSync(reportPath,"utf8");
requirePin("input",input);requirePin("checker",checker);requirePin("report",sealed);
const actual=JSON.stringify(new Function(checker+"\nreturn reviewMatchedFollowing;")()(JSON.parse(input)),null,2)+"\n";
requirePin("report",actual);if(actual!==sealed)throw Error("Whole report mismatch");
fs.writeFileSync(outputPath,actual,"utf8");
console.log(JSON.stringify({status:"PASS_WHOLE_REPORT_EXACT",report:pin(actual),native:0}));
