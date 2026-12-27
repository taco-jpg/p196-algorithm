import fs from "node:fs";
import crypto from "node:crypto";
const expected={
  "input": {
    "bytes": 675574,
    "sha256": "fe69bdf14c3b650b3bcc7dc8bcd4eb8ca3689022f1308a921e05b902792bfcfb",
    "git_blob": "963a37cf63aa33bcfeb2c0a478a36125878a0dbd"
  },
  "checker": {
    "bytes": 34879,
    "sha256": "4fb2577baa399281121bd573e311337c40c74ea79bfb73caa1a81bc9a5077699",
    "git_blob": "c3d76675d036f276a2360d4fb018d5de3273d7e2"
  },
  "report": {
    "bytes": 239053,
    "sha256": "db5ee99a4f1967a8d7b19de35e06affa57fcbe51a0382ee41e6de03b036855cc",
    "git_blob": "47d8110e2c5a8cc337c17f1d2224ea517fd37b7b"
  }
};

const [inputPath,checkerPath,reportPath,outputPath]=process.argv.slice(2);
if(!inputPath||!checkerPath||!reportPath||!outputPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_cut_eight_ninth_r1.js REPORT.json REPLAY.json");
const pin=raw=>{const b=Buffer.from(raw,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};};
const requirePin=(k,raw)=>{if(JSON.stringify(pin(raw))!==JSON.stringify(expected[k]))throw Error("Identity mismatch: "+k);};
const input=fs.readFileSync(inputPath,"utf8"),checker=fs.readFileSync(checkerPath,"utf8"),sealed=fs.readFileSync(reportPath,"utf8");
requirePin("input",input);requirePin("checker",checker);requirePin("report",sealed);
const actual=new Function(checker+"\nreturn reviewCutEightNinthR1;")()(input);
requirePin("report",actual);if(actual!==sealed)throw Error("Whole report mismatch");
fs.writeFileSync(outputPath,actual,"utf8");
console.log(JSON.stringify({status:"PASS_WHOLE_REPORT_EXACT",report:pin(actual),native:0}));
