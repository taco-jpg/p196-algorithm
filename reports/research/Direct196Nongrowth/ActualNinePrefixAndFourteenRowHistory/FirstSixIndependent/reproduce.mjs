import fs from "node:fs";
import crypto from "node:crypto";
const [inputPath,checkerPath,expectedPath,outputPath]=process.argv.slice(2);
if(!inputPath||!checkerPath||!expectedPath||!outputPath)throw Error("Usage: node reproduce.mjs INPUTS.json CHECKER.js REPORT.json REPLAY.json");
const pins={
  "input": {
    "bytes": 571888,
    "sha256": "bc8ea0f9bbb699635f62281d5ba09d16b1dafd6266a9a4ad7e19c8650839e2e1",
    "git_blob": "a87e7280acd42bc3ac6af54efcd24c783e5c0358",
    "created": true,
    "full_readback": true
  },
  "checker": {
    "bytes": 23877,
    "sha256": "79bb9747bde57745f82bbd9f9bf5d6a0fd2ef36cab6b2e21a22c15e722dd1e22",
    "git_blob": "0ac24e3f4eadfda7c42e61dfb063e02788a046ef",
    "created": true,
    "full_readback": true
  },
  "report": {
    "bytes": 41372,
    "sha256": "a94fb97ecbf1f57aeb4dcc3f5e6481da6d8ab1a5b5daaa6597bcb9e581c741bb",
    "git_blob": "e992122ba90140420aa86f7f903f39384593344d",
    "created": true,
    "full_readback": true
  }
};
function verify(path,p){const b=fs.readFileSync(path);if(b.length!==p.bytes||crypto.createHash("sha256").update(b).digest("hex")!==p.sha256)throw Error("Pin mismatch: "+path);const git=crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\\0".replace("\\0","\u0000"))).update(b).digest("hex");if(git!==p.git_blob)throw Error("Git mismatch: "+path);return b.toString("utf8");}
const input=verify(inputPath,pins.input),code=verify(checkerPath,pins.checker),expected=verify(expectedPath,pins.report);
const result=new Function(code+"\nreturn independentReview;")()(JSON.parse(input));
const raw=JSON.stringify(result,null,2)+"\n";if(raw!==expected)throw Error("Complete report mismatch");if(result.failed!==0)throw Error("Review did not pass");fs.writeFileSync(outputPath,raw);process.stdout.write(JSON.stringify({passed:result.passed,findings:result.findings_count,whole_report_equal:true,native:0})+"\n");
