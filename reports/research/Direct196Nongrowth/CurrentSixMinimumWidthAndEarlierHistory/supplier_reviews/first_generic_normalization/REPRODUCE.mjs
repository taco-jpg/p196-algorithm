import {readFileSync,writeFileSync} from "node:fs";
import {createHash} from "node:crypto";
const pins={
  "CHECKER.js": {
    "bytes": 22211,
    "sha256": "d7488a5c7d022060ac57f3b4b4ac15b162b9114e5527cd844504acb32ba2e0e1",
    "git_blob": "c8cddaa10f785b11400c41b6b5c7e9059ff05fa9"
  },
  "INPUTS.json": {
    "bytes": 791923,
    "sha256": "00077954d01a6a41292e74be1093ab41c760042de2c21c33a6a767723db4ae87",
    "git_blob": "7eaa2cef6b0f02a8f01d2c34c089e7ddbc7c2a06"
  },
  "REVIEW.json": {
    "bytes": 42702,
    "sha256": "b17998ee0534f836b8422b9f6ab4fb5f7f7d1571ae2673f05f0746e01f84bb5c",
    "git_blob": "35786d28acd01a9d35f9c7e5169687ca80590092"
  }
};
function read(name){const b=readFileSync(new URL(name,import.meta.url)),p=pins[name];if(b.length!==p.bytes||createHash("sha256").update(b).digest("hex")!==p.sha256)throw Error("pin mismatch "+name);return b.toString("utf8");}
const checker=read("CHECKER.js"),input=JSON.parse(read("INPUTS.json")),expected=read("REVIEW.json");
const actual=JSON.stringify(new Function(checker+";return reviewFirstGenericNormalizationR1;")()(input),null,2)+"\n";
if(actual!==expected)throw Error("whole report differs");
writeFileSync(new URL("REPRODUCED_REVIEW.json",import.meta.url),actual);
process.stdout.write(JSON.stringify({whole_report_exact:true,checks:207,findings:12,report:pins["REVIEW.json"]})+"\n");
