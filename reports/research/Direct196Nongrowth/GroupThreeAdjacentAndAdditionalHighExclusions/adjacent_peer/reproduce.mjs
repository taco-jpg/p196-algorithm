import fs from "node:fs";
import crypto from "node:crypto";
const expected={
  "input": {
    "bytes": 411818,
    "sha256": "8555851de8ee630389b8843ccb2ed6fafc92e5f6e61005465c907ac5b03c0f1f",
    "git_blob": "d3c9818881a3324f62f645d2ac1d00d2e46214b9"
  },
  "checker": {
    "bytes": 34674,
    "sha256": "572f246f69032dbb6125eb4236f68e215559ff4d4092bf18484bca8c3c2497bd",
    "git_blob": "009c7c130647dd215dce27bb49ddda5e00d7abd4"
  },
  "report": {
    "bytes": 164682,
    "sha256": "abda5892b1885bba28c4c5e08f6da90368313b8726089c02a143c013100c43a9",
    "git_blob": "e2226d0db6fc3753eae399ae3de358755ace9523"
  }
};

const [inputPath,checkerPath,reportPath,outputPath]=process.argv.slice(2);
if(!inputPath||!checkerPath||!reportPath||!outputPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_cut_eight_adjacent.js REPORT.json REPLAY.json");
const pin=raw=>{const b=Buffer.from(raw,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};};
const requirePin=(k,raw)=>{if(JSON.stringify(pin(raw))!==JSON.stringify(expected[k]))throw Error("Identity mismatch: "+k);};
const input=fs.readFileSync(inputPath,"utf8"),checker=fs.readFileSync(checkerPath,"utf8"),sealed=fs.readFileSync(reportPath,"utf8");
requirePin("input",input);requirePin("checker",checker);requirePin("report",sealed);
const actual=new Function(checker+"\nreturn reviewCutEightAdjacent;")()(input);
requirePin("report",actual);if(actual!==sealed)throw Error("Whole report mismatch");
fs.writeFileSync(outputPath,actual,"utf8");
console.log(JSON.stringify({status:"PASS_WHOLE_REPORT_EXACT",report:pin(actual),native:0}));
