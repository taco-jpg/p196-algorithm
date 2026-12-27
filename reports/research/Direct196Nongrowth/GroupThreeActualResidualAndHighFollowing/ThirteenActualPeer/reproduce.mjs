import fs from "node:fs";
import crypto from "node:crypto";
const expected={
  "input": {
    "bytes": 938570,
    "sha256": "ba2ee304c895952c7903359dd3b6f3f65a28e3488ddd6d05ef12294e2d7cee69",
    "git_blob": "31dfa8eda65440becd93fbfb30cd2a4591833b81"
  },
  "checker": {
    "bytes": 18215,
    "sha256": "5efc1b964128569417f0471f8a1079ce46f5c4b0589a96cc44d21994f5c13d5d",
    "git_blob": "d12caca2a40e56e8ac2cc9c50249d65956215867"
  },
  "report": {
    "bytes": 31589,
    "sha256": "a00ec989bd2b647c82618aed3039a9a32ebb4f2c9f88b01e175c38de2b4c049a",
    "git_blob": "156b060a4eaddc0ec80bd47626324674586e1ec4"
  }
};
const [inputPath,checkerPath,reportPath,outputPath]=process.argv.slice(2);
if(!inputPath||!checkerPath||!reportPath||!outputPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_seven_thirteen_actual_impossible.js REPORT.json REPLAY.json");
const pin=raw=>{const b=Buffer.from(raw,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};};
const requirePin=(k,raw)=>{if(JSON.stringify(pin(raw))!==JSON.stringify(expected[k]))throw Error("Identity mismatch: "+k);};
const input=fs.readFileSync(inputPath,"utf8"),checker=fs.readFileSync(checkerPath,"utf8"),sealed=fs.readFileSync(reportPath,"utf8");
requirePin("input",input);requirePin("checker",checker);requirePin("report",sealed);
const actual=new Function(checker+"\nreturn reviewSevenThirteenActualImpossible;")()(input);
requirePin("report",actual);if(actual!==sealed)throw Error("Whole report mismatch");
fs.writeFileSync(outputPath,actual,"utf8");
console.log(JSON.stringify({status:"PASS_WHOLE_REPORT_EXACT",report:pin(actual),native:0}));
