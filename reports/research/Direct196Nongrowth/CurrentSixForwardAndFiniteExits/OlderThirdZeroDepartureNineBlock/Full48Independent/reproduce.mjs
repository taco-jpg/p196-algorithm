import { readFile } from "node:fs/promises";
import { createHash } from "node:crypto";
import { resolve } from "node:path";
const root=resolve(process.argv[2]||".");
const specs=[
  [
    "CHECK.js",
    {
      "bytes": 26553,
      "sha256": "1a00befda3b5e456136f965ebd6f0bb8e71ea2aad19019515709cdfc343f0577",
      "git_blob": "a0eb8fcd67fd49febdfbb159e41a7be2f34386f1"
    }
  ],
  [
    "REVIEW_INPUTS.json",
    {
      "bytes": 899333,
      "sha256": "3783a1fd5299ce1ba1f5a815937f4f4cbb7506578d111314906c02a46d24ac7b",
      "git_blob": "5db0c5b39b79f61c4559587f77b35c441514a1fa"
    }
  ],
  [
    "INDEPENDENT_REVIEW.json",
    {
      "bytes": 269695,
      "sha256": "95bbf0ef2d0546448b52ff02ed6392db61bfc1d3217211ceb4c1b9594fe01997",
      "git_blob": "5a273fda4f285d6fc1ba82284d94b08886e0158c"
    }
  ]
];
function pin(raw){const b=Buffer.from(raw,"utf8");return {bytes:b.length,sha256:createHash("sha256").update(b).digest("hex"),git_blob:createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+String.fromCharCode(0)),b])).digest("hex")};}
const bodies={};
for(const [name,expected] of specs){const raw=await readFile(resolve(root,name),"utf8"),got=pin(raw);for(const key of Object.keys(expected))if(got[key]!==expected[key])throw Error(name+" "+key+" mismatch");bodies[name]=raw;}
const report=new Function("input",bodies["CHECK.js"])(JSON.parse(bodies["REVIEW_INPUTS.json"]));
const actual=JSON.stringify(report,null,2)+"\n";
if(actual!==bodies["INDEPENDENT_REVIEW.json"])throw Error("Whole report differs");
process.stdout.write(JSON.stringify({status:"PASS_WHOLE_REPORT_EXACT",checks:report.passed,findings:report.findings.length,report:pin(actual),native:0},null,2)+"\n");
