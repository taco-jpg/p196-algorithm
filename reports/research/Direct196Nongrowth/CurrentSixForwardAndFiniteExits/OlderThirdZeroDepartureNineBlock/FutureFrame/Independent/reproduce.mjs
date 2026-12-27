import { readFile } from "node:fs/promises";
import { createHash } from "node:crypto";
import { resolve } from "node:path";
const root=resolve(process.argv[2]||".");
const specs=[
  [
    "CHECK.js",
    {
      "bytes": 20459,
      "sha256": "2508b0a14a8ad50479f9f4b1131c668675814fcffbe87fd7ce925de76becd4bc",
      "git_blob": "f77075e5d99aba0d36dd798212171d907c62951f"
    }
  ],
  [
    "REVIEW_INPUTS.json",
    {
      "bytes": 867296,
      "sha256": "525c75de60b814c0a5194af9c5c98e54f5f2aacd0feefc265f30ad23be85d5c7",
      "git_blob": "d0576df7cc420ac338e2f81df3f063123d04800f"
    }
  ],
  [
    "INDEPENDENT_REVIEW.json",
    {
      "bytes": 99286,
      "sha256": "b900adafef7e635fafbb8c7b72ab82f427bde672ae56a8b0ec25341813bd05ec",
      "git_blob": "b84f6f7ff322e8aae3392e2bb5bd85dc6b905a21"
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
