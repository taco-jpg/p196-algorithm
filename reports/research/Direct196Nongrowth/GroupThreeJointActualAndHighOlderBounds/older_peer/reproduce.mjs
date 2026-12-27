import fs from "node:fs";
import crypto from "node:crypto";
const expected={
  "input": {
    "bytes": 324997,
    "sha256": "828f1ba006bf6647b078bc760c8bd0e1fccb4de9072442815d2473207e70a29f",
    "git_blob": "aefaed128b753b9b7f52eaf7f848a54c96786467"
  },
  "checker": {
    "bytes": 19521,
    "sha256": "d406a9589812a5d9d6123b6790025f65724d8edd1ca57cddbb60906b9d6d5c77",
    "git_blob": "08da68a9f20d8384bb834ac5300025b4e0e491a4"
  },
  "report": {
    "bytes": 15156,
    "sha256": "d7dbf58f165de032fe8421f7d83da76653b2f0e99ce38799f7d8b8c0ff487146",
    "git_blob": "4a6899a3912a530ccb1a3da8a8ca9ecd6d28fba5"
  }
};

const [inputPath,checkerPath,reportPath,outputPath]=process.argv.slice(2);
if(!inputPath||!checkerPath||!reportPath||!outputPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_high_older_following.js REPORT.json REPLAY.json");
const pin=raw=>{const b=Buffer.from(raw,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};};
const requirePin=(k,raw)=>{if(JSON.stringify(pin(raw))!==JSON.stringify(expected[k]))throw Error("Identity mismatch: "+k);};
const input=fs.readFileSync(inputPath,"utf8"),checker=fs.readFileSync(checkerPath,"utf8"),sealed=fs.readFileSync(reportPath,"utf8");
requirePin("input",input);requirePin("checker",checker);requirePin("report",sealed);
const actual=JSON.stringify(new Function(checker+"\nreturn reviewHighOlderFollowing;")()(JSON.parse(input)),null,2)+"\n";
requirePin("report",actual);if(actual!==sealed)throw Error("Whole report mismatch");
fs.writeFileSync(outputPath,actual,"utf8");
console.log(JSON.stringify({status:"PASS_WHOLE_REPORT_EXACT",report:pin(actual),native:0}));
