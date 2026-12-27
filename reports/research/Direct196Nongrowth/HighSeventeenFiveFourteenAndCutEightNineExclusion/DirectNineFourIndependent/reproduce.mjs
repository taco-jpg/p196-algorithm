import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const expected={
  "input": {
    "bytes": 769679,
    "sha256": "d2a0973f22d80d32118a03f563303a2c042b4209ecfedb86803c15cc974c4629",
    "git_blob": "cf1c16c3b524ce95ccba0f2ce13da5290308e26f",
    "created": true,
    "whole_readback": true
  },
  "checker": {
    "bytes": 48641,
    "sha256": "f255d887de000345010678ee2b0f2e6f392801fe831deabf5ceb93f9710b4cf0",
    "git_blob": "04e47585e944f058768f16247c19a95a9f7cb79b",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 349397,
    "sha256": "eaf871f0350530e65935cd22a2528b26153d2dc292efad619eae7ae09a777dde",
    "git_blob": "726a1a2ac955061e167424f44f4805f9aa88f848",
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
if(!inputPath||!checkerPath||!reportPath)throw Error("Usage: node reproduce.mjs INPUTS.json review_high17_nine_four_continuation.js REPORT.json REPLAY.json");
const input=readFileSync(inputPath,"utf8"),checker=readFileSync(checkerPath,"utf8"),original=readFileSync(reportPath,"utf8");
verify("input",input);verify("checker",checker);verify("report",original);
const review=new Function(checker+"\nreturn reviewHighSeventeenNineFourContinuation;")();
const actual=JSON.stringify(review(JSON.parse(input)),null,2)+"\n";
verify("report",actual);
if(actual!==original)throw Error("Complete report differs");
writeFileSync(outPath,actual);
const r=JSON.parse(actual);
process.stdout.write(JSON.stringify({status:r.status,checks:r.check_count,findings:r.finding_count,whole_report_equal:true,report:pin(actual),native_calls:0,host_Lean_calls:0})+"\n");
