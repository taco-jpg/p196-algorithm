import fs from "node:fs";
import crypto from "node:crypto";
const expected={
  "input": {
    "bytes": 372750,
    "sha256": "c4b2bdf9ef9946a6e6cd349045274ade1b9d7eed7fe4153d0fdf1729490aaa0f",
    "git_blob": "893df0b88995ddd04e26a7724f33aa291b642664"
  },
  "checker": {
    "bytes": 33083,
    "sha256": "cb6f17c16a1f619606815a305573f581003e33a21137243522f6f74f829d0f91",
    "git_blob": "02b6bcae205c76c6fed3d34a5afcb07640f39a75"
  },
  "report": {
    "bytes": 45619,
    "sha256": "359aa115b3e3c90259e5765dbc44fe14231f3fe4d6663ebe025fca8987fbe185",
    "git_blob": "d2dea7a951d11b6682d1a62b59298ea85d7e2385"
  }
};

const [inputPath,checkerPath,reportPath,outputPath]=process.argv.slice(2);
if(!inputPath||!checkerPath||!reportPath||!outputPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_high_matched27.js REPORT.json REPLAY.json");
const pin=raw=>{const b=Buffer.from(raw,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};};
const requirePin=(k,raw)=>{if(JSON.stringify(pin(raw))!==JSON.stringify(expected[k]))throw Error("Identity mismatch: "+k);};
const input=fs.readFileSync(inputPath,"utf8"),checker=fs.readFileSync(checkerPath,"utf8"),sealed=fs.readFileSync(reportPath,"utf8");
requirePin("input",input);requirePin("checker",checker);requirePin("report",sealed);
const actual=JSON.stringify(new Function(checker+"\nreturn reviewHighMatched27;")()(JSON.parse(input)),null,2)+"\n";
requirePin("report",actual);if(actual!==sealed)throw Error("Whole report mismatch");
fs.writeFileSync(outputPath,actual,"utf8");
console.log(JSON.stringify({status:"PASS_WHOLE_REPORT_EXACT",report:pin(actual),native:0}));
