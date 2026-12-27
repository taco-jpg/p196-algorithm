import fs from "node:fs";
import crypto from "node:crypto";
const expected={
  "input": {
    "bytes": 940131,
    "sha256": "708bfd3b274afb07b2d4d707d1ed026f0900099064a85427afd62bc43846a074",
    "git_blob": "27f9558183eef070b4dcce2c51c490afa19f27c7"
  },
  "checker": {
    "bytes": 29286,
    "sha256": "9e0323bbc53f69f9f06a4fc099130093981b85f5a055de3901724d36c354f2e4",
    "git_blob": "f4469e4feb40adfd9d7cc38b503347612d576cfe"
  },
  "report": {
    "bytes": 558722,
    "sha256": "7290a5801969d75385a2138a85012cd2b1694cbedf202dfe23fd54a573662c81",
    "git_blob": "b0c2b66e6d7328910b9aa847903d0805f693d36a"
  }
};

const [inputPath,checkerPath,reportPath,outputPath]=process.argv.slice(2);
if(!inputPath||!checkerPath||!reportPath||!outputPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_short_residual_composition.js REPORT.json REPLAY.json");
const pin=raw=>{const b=Buffer.from(raw,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};};
const requirePin=(k,raw)=>{if(JSON.stringify(pin(raw))!==JSON.stringify(expected[k]))throw Error("Identity mismatch: "+k);};
const input=fs.readFileSync(inputPath,"utf8"),checker=fs.readFileSync(checkerPath,"utf8"),sealed=fs.readFileSync(reportPath,"utf8");
requirePin("input",input);requirePin("checker",checker);requirePin("report",sealed);
const actual=new Function(checker+"\nreturn reviewShortResidualComposition;")()(input);
requirePin("report",actual);if(actual!==sealed)throw Error("Whole report mismatch");
fs.writeFileSync(outputPath,actual,"utf8");
console.log(JSON.stringify({status:"PASS_WHOLE_REPORT_EXACT",report:pin(actual),native:0}));
