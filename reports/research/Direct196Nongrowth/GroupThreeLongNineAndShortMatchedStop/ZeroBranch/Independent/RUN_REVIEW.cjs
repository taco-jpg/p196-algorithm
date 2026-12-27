"use strict";
const fs=require("fs"),crypto=require("crypto");
const pins={
  "checker": {
    "bytes": 30617,
    "sha256": "735f3670128c264a51c2f35f8e72fb96cbbf13f24873b3ab8ea03e2f2125947c",
    "git_blob": "9e4ec261d1e2d18991f32070a7cd82005b27b359"
  },
  "input": {
    "bytes": 450065,
    "sha256": "fd529a50ba8cb63c6cc6aa10b236451aa9fb1d1dfa662a34c3527d9ccc6df53e",
    "git_blob": "1cf185bcb8afb094e7dc77e2a25007be68eeafd7"
  },
  "report": {
    "bytes": 160612,
    "sha256": "90fbe0fbe54e867de932d5c3b5fd85be276d351022288361e242c0518db4fad4",
    "git_blob": "cf5639094bf38848a20913314833816302f1098c"
  }
};
function readPinned(path,p){const b=fs.readFileSync(path);const sha=crypto.createHash("sha256").update(b).digest("hex");if(b.length!==p.bytes||sha!==p.sha256)throw Error("Input pin mismatch: "+path);return b.toString("utf8");}
const [codePath,inputPath,outPath]=process.argv.slice(2);if(!codePath||!inputPath||!outPath)throw Error("Usage: node RUN_REVIEW.cjs CHECKER.js INPUTS.json REVIEW.json");
const code=readPinned(codePath,pins.checker),input=readPinned(inputPath,pins.input);
const raw=JSON.stringify(new Function(code)()(JSON.parse(input)),null,2)+"\n";
const b=Buffer.from(raw,"utf8");if(b.length!==pins.report.bytes||crypto.createHash("sha256").update(b).digest("hex")!==pins.report.sha256)throw Error("Whole report mismatch");
fs.writeFileSync(outPath,b);process.stdout.write(JSON.stringify({whole_report_exact:true,report:pins.report})+"\n");
