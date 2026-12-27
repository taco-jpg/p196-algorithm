import fs from "node:fs";
import crypto from "node:crypto";
const [inputPath,checkerPath,expectedPath,outputPath]=process.argv.slice(2);
if(!inputPath||!checkerPath||!expectedPath||!outputPath)throw Error("Usage: node reproduce.mjs INPUTS.json CHECKER.js REPORT.json REPLAY.json");
const pins={
  "input": {
    "bytes": 326057,
    "sha256": "8251db85f8b1209fb8277def30feaf294adbef5c7e83ae8d8d9ae88e5cfc6d91",
    "git_blob": "c8e06de59947b050c1e055cb52e458d7789ac922",
    "created": true,
    "full_readback": true
  },
  "checker": {
    "bytes": 19895,
    "sha256": "805938c8b34259ee40461add00000bd044a097c962102eab3e7f45b2b6506a0f",
    "git_blob": "fae885b24e17b5d09e46cc19c89e4ebe4c579b16",
    "created": true,
    "full_readback": true
  },
  "report": {
    "bytes": 20004,
    "sha256": "92fe71b7753fdbf68ac06a830debd7abaa0b5dd59f23cd07428897620d09e6bf",
    "git_blob": "e25085d4d7c5982b8b156c9f098624aea5e85f45",
    "created": true,
    "full_readback": true
  }
};
function verify(path,p){const b=fs.readFileSync(path);if(b.length!==p.bytes||crypto.createHash("sha256").update(b).digest("hex")!==p.sha256)throw Error("Pin mismatch "+path);const git=crypto.createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length),Buffer.from([0]),b])).digest("hex");if(git!==p.git_blob)throw Error("Git mismatch "+path);return b.toString("utf8");}
const input=verify(inputPath,pins.input),code=verify(checkerPath,pins.checker),expected=verify(expectedPath,pins.report);
const result=new Function(code+"\nreturn reviewActualNine;")()(JSON.parse(input));const raw=JSON.stringify(result,null,2)+"\n";if(raw!==expected)throw Error("Whole report mismatch");if(result.failed!==0)throw Error("Failed review");fs.writeFileSync(outputPath,raw);process.stdout.write(JSON.stringify({passed:result.passed,findings:result.findings_count,whole_report_equal:true,native:0})+"\n");
