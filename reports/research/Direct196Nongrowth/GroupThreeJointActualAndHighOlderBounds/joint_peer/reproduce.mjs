import fs from "node:fs";
import crypto from "node:crypto";
const expected={
  "input": {
    "bytes": 117103,
    "sha256": "14d26d9aff80d24a3d4cfdf5cc95ff2fefbd19f147a07bb126f3718c20a10cfc",
    "git_blob": "0e38c6c11600963118785cf4b544746517fcba56"
  },
  "checker": {
    "bytes": 26026,
    "sha256": "aec3fb0089b967058860e06b7c3389877bcf22f2b57280118fe891899306c2c4",
    "git_blob": "022d7686e76721bd8895be9c5f2cf2f119898df7"
  },
  "report": {
    "bytes": 38633,
    "sha256": "6a7619d8fcae36fa480772f1c86d7bef58103651362efd8b14dd0285582fb4df",
    "git_blob": "14ab6fcdd930a55345dcf9002193bc48012f68e8"
  }
};

const [inputPath,checkerPath,reportPath,outputPath]=process.argv.slice(2);
if(!inputPath||!checkerPath||!reportPath||!outputPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_joint_residual.js REPORT.json REPLAY.json");
const pin=raw=>{const b=Buffer.from(raw,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};};
const requirePin=(k,raw)=>{if(JSON.stringify(pin(raw))!==JSON.stringify(expected[k]))throw Error("Identity mismatch: "+k);};
const input=fs.readFileSync(inputPath,"utf8"),checker=fs.readFileSync(checkerPath,"utf8"),sealed=fs.readFileSync(reportPath,"utf8");
requirePin("input",input);requirePin("checker",checker);requirePin("report",sealed);
const actual=JSON.stringify(new Function(checker+"\nreturn reviewJointResidual;")()(JSON.parse(input)),null,2)+"\n";
requirePin("report",actual);if(actual!==sealed)throw Error("Whole report mismatch");
fs.writeFileSync(outputPath,actual,"utf8");
console.log(JSON.stringify({status:"PASS_WHOLE_REPORT_EXACT",report:pin(actual),native:0}));
