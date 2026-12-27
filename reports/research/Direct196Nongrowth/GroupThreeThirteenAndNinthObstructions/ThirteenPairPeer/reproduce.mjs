import fs from "node:fs";
import crypto from "node:crypto";
const expected={
  "input": {
    "bytes": 843762,
    "sha256": "377406643dbcc3f57caa4144e44065dc2ab6f8b10745182ce58af0a71f09c78c",
    "git_blob": "a9078ed1fb3be98ebb3c92dfb284dbb186e4ee01"
  },
  "checker": {
    "bytes": 39703,
    "sha256": "7935c02fe13ca089fd9a8cbdd5316dcb3ba6a5f4768071a770b46a537c389aa2",
    "git_blob": "a5c564fc6301101328d09a4ea277d3f7dee85b51"
  },
  "report": {
    "bytes": 277696,
    "sha256": "584719dc0641f6bd54a477a9b8405e84a67bf320665a8b5194fc05d4c92dcad8",
    "git_blob": "82ab762573b3b4114336a88f16baf590307a2f57"
  }
};
const [inputPath,checkerPath,reportPath,outputPath]=process.argv.slice(2);
if(!inputPath||!checkerPath||!reportPath||!outputPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_seven_thirteen_pair.js REPORT.json REPLAY.json");
const pin=raw=>{const b=Buffer.from(raw,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};};
const requirePin=(k,raw)=>{if(JSON.stringify(pin(raw))!==JSON.stringify(expected[k]))throw Error("Identity mismatch: "+k);};
const input=fs.readFileSync(inputPath,"utf8"),checker=fs.readFileSync(checkerPath,"utf8"),sealed=fs.readFileSync(reportPath,"utf8");
requirePin("input",input);requirePin("checker",checker);requirePin("report",sealed);
const actual=new Function(checker+"\nreturn reviewSevenThirteenPair;")()(input);
requirePin("report",actual);if(actual!==sealed)throw Error("Whole report mismatch");
fs.writeFileSync(outputPath,actual,"utf8");
console.log(JSON.stringify({status:"PASS_WHOLE_REPORT_EXACT",report:pin(actual),native:0}));
