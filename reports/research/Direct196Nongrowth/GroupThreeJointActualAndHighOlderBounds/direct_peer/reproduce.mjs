import fs from "node:fs";
import crypto from "node:crypto";
const expected={
  "input": {
    "bytes": 631425,
    "sha256": "fcd74c0dfa6583db4eefadd5f319d3cceb4a3add5dcaa6c782e8865f18357ee5",
    "git_blob": "b7333394509b37080920ed5d00d3b479eb9019b4"
  },
  "checker": {
    "bytes": 46488,
    "sha256": "6248c7d05e94cd3e2484cbf02a3ec45ca5b0c98364e4e28ece81d4e2eb97385a",
    "git_blob": "feb37d330d31ff970cc6bc7e0a0469d81d645fdc"
  },
  "report": {
    "bytes": 184719,
    "sha256": "c6f3b6bb40f522b53084a5b2920ff0da0118559bbb3e9fa0f2a95d8e9d9f1bc8",
    "git_blob": "a1e21e588ecafe245087dc0ec79df6f5a33936bb"
  }
};

const [inputPath,checkerPath,reportPath,outputPath]=process.argv.slice(2);
if(!inputPath||!checkerPath||!reportPath||!outputPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_ten_eleven_physical_actual.js REPORT.json REPLAY.json");
const pin=raw=>{const b=Buffer.from(raw,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};};
const requirePin=(k,raw)=>{if(JSON.stringify(pin(raw))!==JSON.stringify(expected[k]))throw Error("Identity mismatch: "+k);};
const input=fs.readFileSync(inputPath,"utf8"),checker=fs.readFileSync(checkerPath,"utf8"),sealed=fs.readFileSync(reportPath,"utf8");
requirePin("input",input);requirePin("checker",checker);requirePin("report",sealed);
const actual=JSON.stringify(new Function(checker+"\nreturn reviewTenElevenPhysicalActual;")()(JSON.parse(input)),null,2)+"\n";
requirePin("report",actual);if(actual!==sealed)throw Error("Whole report mismatch");
fs.writeFileSync(outputPath,actual,"utf8");
console.log(JSON.stringify({status:"PASS_WHOLE_REPORT_EXACT",report:pin(actual),native:0}));
