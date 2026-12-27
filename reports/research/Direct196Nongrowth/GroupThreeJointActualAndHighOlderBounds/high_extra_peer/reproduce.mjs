import fs from "node:fs";
import crypto from "node:crypto";
const expected={
  "input": {
    "bytes": 458279,
    "sha256": "951058272e1e6ee0e9dd6aa2166993bdec8a103afc6d3c9971fc1d5817eb7b50",
    "git_blob": "1de7a2d15bc55ab205d909fc1b94b4b624bc0cdf"
  },
  "checker": {
    "bytes": 31080,
    "sha256": "ade4132cc55579e2044422c977045a93fed73957792af010ff3ccdee364f0bb1",
    "git_blob": "48b65f7d248aa9b496a735bd94cce3120f32782c"
  },
  "report": {
    "bytes": 79364,
    "sha256": "405777a478470b57a23424b12ffa2ee056fba71fb7f00ff6c14d3941e8f703fb",
    "git_blob": "821b0934a9e5e8cc93990cd3832211575e0d82b8"
  }
};

const [inputPath,checkerPath,reportPath,outputPath]=process.argv.slice(2);
if(!inputPath||!checkerPath||!reportPath||!outputPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_high_extra.js REPORT.json REPLAY.json");
const pin=raw=>{const b=Buffer.from(raw,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};};
const requirePin=(k,raw)=>{if(JSON.stringify(pin(raw))!==JSON.stringify(expected[k]))throw Error("Identity mismatch: "+k);};
const input=fs.readFileSync(inputPath,"utf8"),checker=fs.readFileSync(checkerPath,"utf8"),sealed=fs.readFileSync(reportPath,"utf8");
requirePin("input",input);requirePin("checker",checker);requirePin("report",sealed);
const actual=JSON.stringify(new Function(checker+"\nreturn reviewHighExtra;")()(JSON.parse(input)),null,2)+"\n";
requirePin("report",actual);if(actual!==sealed)throw Error("Whole report mismatch");
fs.writeFileSync(outputPath,actual,"utf8");
console.log(JSON.stringify({status:"PASS_WHOLE_REPORT_EXACT",report:pin(actual),native:0}));
