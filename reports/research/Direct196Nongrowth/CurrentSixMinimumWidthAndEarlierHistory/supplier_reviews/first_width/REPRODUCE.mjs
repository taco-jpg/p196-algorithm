import {readFileSync,writeFileSync} from "node:fs";
import {createHash} from "node:crypto";
const pins={
  "CHECKER.js": {
    "bytes": 25561,
    "sha256": "315c18ae23119c5581fa0f71e32ae1095556d31eb5eb0cd42ee7cf0c27fa5022",
    "git_blob": "103a2bc541db5cb3dca13c77db9d011a10518ad3"
  },
  "INPUTS.json": {
    "bytes": 924195,
    "sha256": "51a9056792a7b179d17a41340d4e6f1ff4928ba3e30b66d38815254542c94cc5",
    "git_blob": "f4a78665dce15fb5fbdf2f0fc5f691ad2b272efc"
  },
  "REVIEW.json": {
    "bytes": 64019,
    "sha256": "5dc9b55b51cfcee6d0afdab257c2424712dbd0ad1d975a700473be9ad583c73b",
    "git_blob": "00bf8b9abae6166f81870a5a9b33e5be43491cd5"
  }
};
function read(name){const b=readFileSync(new URL(name,import.meta.url)),p=pins[name];if(b.length!==p.bytes||createHash("sha256").update(b).digest("hex")!==p.sha256)throw Error("pin mismatch "+name);return b.toString("utf8");}
const checker=read("CHECKER.js"),input=JSON.parse(read("INPUTS.json")),expected=read("REVIEW.json");
const actual=JSON.stringify(new Function(checker+";return reviewFirstMinimumWidthR1;")()(input),null,2)+"\n";
if(actual!==expected)throw Error("whole report differs");
writeFileSync(new URL("REPRODUCED_REVIEW.json",import.meta.url),actual);
process.stdout.write(JSON.stringify({whole_report_exact:true,checks:133,findings:15,report:pins["REVIEW.json"]})+"\n");
