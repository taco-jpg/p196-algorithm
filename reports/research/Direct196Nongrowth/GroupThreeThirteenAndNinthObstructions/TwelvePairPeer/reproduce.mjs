import fs from "node:fs";
import crypto from "node:crypto";
const expected={
  "input": {
    "bytes": 880554,
    "sha256": "eba2b4812cf2cbffd7ff2d1f05bb68eb49904329fcd64e58d83516bd7ac41ded",
    "git_blob": "c6b4017023d5e6c7f4007919b83946fb3167d053"
  },
  "checker": {
    "bytes": 32102,
    "sha256": "50e0d8a64ef8529c48ba9999e7436d281ae84f565f6ae5cdd882f5b5df67c32e",
    "git_blob": "7a1cf8429e31662df12c82c8549a736eee224bd5"
  },
  "report": {
    "bytes": 232889,
    "sha256": "faaca89a95763a95a72c053e62b7f61a236a85e9f59af03eee71e1d273e8e5f8",
    "git_blob": "1cc72f52511600cbeabe9213a736d5092e7dc8a8"
  }
};
const [inputPath,checkerPath,reportPath,outputPath]=process.argv.slice(2);
if(!inputPath||!checkerPath||!reportPath||!outputPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_seven_twelve_pair.js REPORT.json REPLAY.json");
const pin=raw=>{const b=Buffer.from(raw,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};};
const requirePin=(name,raw)=>{if(JSON.stringify(pin(raw))!==JSON.stringify(expected[name]))throw Error("Identity mismatch: "+name);};
const input=fs.readFileSync(inputPath,"utf8"),checker=fs.readFileSync(checkerPath,"utf8"),sealed=fs.readFileSync(reportPath,"utf8");
requirePin("input",input);requirePin("checker",checker);requirePin("report",sealed);
const result=new Function(checker+"\nreturn reviewSevenTwelvePair;")()(input);
requirePin("report",result);if(result!==sealed)throw Error("Whole report mismatch");
fs.writeFileSync(outputPath,result,"utf8");
console.log(JSON.stringify({status:"PASS_WHOLE_REPORT_EXACT",report:pin(result),native_stages:0}));
