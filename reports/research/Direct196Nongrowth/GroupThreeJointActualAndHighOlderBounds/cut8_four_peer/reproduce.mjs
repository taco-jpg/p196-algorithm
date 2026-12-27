import fs from "node:fs";
import crypto from "node:crypto";
const expected={
  "input": {
    "bytes": 510999,
    "sha256": "32a567316cd3a1f700fe3a105551151d4980d3e0dbd6adce62cf130afd3e7985",
    "git_blob": "53c59d1642a29811e06d7931190ba8c3e615c646"
  },
  "checker": {
    "bytes": 38392,
    "sha256": "a6286b0fb4ceccd80172dc419cb727a670184c1360b59b4a9fca214e7733b339",
    "git_blob": "3b92284e6d12aaf79fb40f1e37deff39640806be"
  },
  "report": {
    "bytes": 271133,
    "sha256": "18c57fbaef9bc2c7c1e79a93cbb1a031970adf1a626fad77be35b64eabda5dd9",
    "git_blob": "02149662f1611f58beab14b0acf6c675e2bf2846"
  }
};

const [inputPath,checkerPath,reportPath,outputPath]=process.argv.slice(2);
if(!inputPath||!checkerPath||!reportPath||!outputPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_cut_eight_four_following.js REPORT.json REPLAY.json");
const pin=raw=>{const b=Buffer.from(raw,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};};
const requirePin=(k,raw)=>{if(JSON.stringify(pin(raw))!==JSON.stringify(expected[k]))throw Error("Identity mismatch: "+k);};
const input=fs.readFileSync(inputPath,"utf8"),checker=fs.readFileSync(checkerPath,"utf8"),sealed=fs.readFileSync(reportPath,"utf8");
requirePin("input",input);requirePin("checker",checker);requirePin("report",sealed);
const actual=new Function(checker+"\nreturn reviewCutEightFourFollowing;")()(input);
requirePin("report",actual);if(actual!==sealed)throw Error("Whole report mismatch");
fs.writeFileSync(outputPath,actual,"utf8");
console.log(JSON.stringify({status:"PASS_WHOLE_REPORT_EXACT",report:pin(actual),native:0}));
