import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 302018,
    "sha256": "ae89b7168b7574158489fd1d06bacfb80e454f94cbef8d5d8c27c4566c57bbfa",
    "git_blob": "ad06636aea497e94bf5821c322d006fea4397025",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 40459,
    "sha256": "cef0a7a6f00173bb26f16428c248d56b48a06dc73067e066f71e0b8b2b61bedc",
    "git_blob": "84f28102f2737f709286b197f6115697487ad81a",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 1429943,
    "sha256": "abbec981109b221550674e9dd7111ee77b322801a770e2eff92c203f9da198ff",
    "git_blob": "200d450ed48025b97865008daf81780cc2429cbc",
    "created": true,
    "whole_readback": true
  }
};
function pin(raw){
 const b=Buffer.from(raw,"utf8");
 return {bytes:b.length,sha256:createHash("sha256").update(b).digest("hex"),
 git_blob:createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};
}
function verify(label,raw){
 const p=pin(raw),e=expected[label];
 for(const k of ["bytes","sha256","git_blob"])if(p[k]!==e[k])throw Error(label+" "+k+" mismatch");
}
const [inputPath,checkerPath,reportPath,outPath="REPLAY.json"]=process.argv.slice(2);
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_nine_arm_generic66.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewNineArmGeneric66;")();
const actual=JSON.stringify(review(JSON.parse(input)));
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
