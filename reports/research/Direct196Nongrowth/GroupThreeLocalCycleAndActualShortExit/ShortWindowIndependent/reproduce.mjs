import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
const root=process.argv[2]||".";
const expected={
  "program": {
    "bytes": 43839,
    "sha256": "0b9e54519effd3b8231dd937f402e3b97b54c69bb4880d32e21a7654ff728c06",
    "git_blob": "f8bedbe3898d17e7e5cb754c876bed3bae082432"
  },
  "parts": [
    {
      "bytes": 633693,
      "sha256": "9c376b70ac90269b0fd4046223619dd7ab5f66a6cd3c4bfe047060e9842aed7d",
      "git_blob": "b5575f3568cc3230f274e9ff28a040858bfb99c0"
    },
    {
      "bytes": 607238,
      "sha256": "be955c6a8138e0b185a73a0ab5d05970446d349aeb64efee4eaa723e4452856f",
      "git_blob": "a566d7f699da563712dda22d45e3c131221003df"
    }
  ],
  "input": {
    "bytes": 1240931,
    "sha256": "02eec5b129c593262cf33b7006d5c097fc44f733cd7e4df250f14ee5c6e1c520",
    "git_blob": "7d0bcc556463ff3bd5cac6bfc1e1b72361fa8995"
  },
  "report": {
    "bytes": 222497,
    "sha256": "2a47ff67898513a094a24dc4409186755e397d515048eb20ff933165172e2dbd",
    "git_blob": "9a6ac58fcf5a2749d8d6de7e9a9194b0462749b2"
  }
};
function pin(s){const b=Buffer.from(s,"utf8");const header=Buffer.concat([Buffer.from("blob "+b.length,"ascii"),Buffer.from([0])]);return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(header).update(b).digest("hex")};}
function check(name,s,p){const q=pin(s);for(const k of ["bytes","sha256","git_blob"])if(q[k]!==p[k])throw Error(name+" "+k+" mismatch");return s;}
const program=check("CHECK.js",fs.readFileSync(path.join(root,"CHECK.js"),"utf8"),expected.program);
const parts=expected.parts.map((p,i)=>check("INPUTS.part"+(i+1)+".txt",fs.readFileSync(path.join(root,"INPUTS.part"+(i+1)+".txt"),"utf8"),p));
const raw=check("whole input",parts.join(""),expected.input);
const report=new Function("input",program)(JSON.parse(raw));
const out=JSON.stringify(report,null,2)+"\n";check("whole report",out,expected.report);
const original=fs.readFileSync(path.join(root,"REPORT.json"),"utf8");if(out!==original)throw Error("Original report bytes differ");
fs.writeFileSync(path.join(root,"REPORT.reproduced.json"),out);
process.stdout.write(JSON.stringify({status:"PASS",checks:report.passed,findings:report.findings.length,pin:pin(out)})+"\n");
