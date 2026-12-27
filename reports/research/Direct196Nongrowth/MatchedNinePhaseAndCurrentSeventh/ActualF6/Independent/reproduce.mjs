import fs from "node:fs/promises";
import path from "node:path";
import crypto from "node:crypto";
import {fileURLToPath} from "node:url";
const dir=path.resolve(process.argv[2]||path.dirname(fileURLToPath(import.meta.url)));
const specs=[
  {
    "file": "review.js",
    "bytes": 39743,
    "sha256": "b860bb35241ec45d0ce1986a965a03c7623cf395a9ada5f81e7083d08d926f43",
    "git_blob": "6fbc6bc0b8693e02f19b9d0f800619a464deb887",
    "genuine": true,
    "full_readback": true
  },
  {
    "file": "INPUTS.part1.txt",
    "bytes": 987919,
    "sha256": "7b54af5809127c306d836b83b8079fd3b0a15713d4fc2b1f25f46b7e7a4bf694",
    "git_blob": "4b1138630d8c46469b200f78891a3cf9fdf209f3",
    "genuine": true,
    "full_readback": true
  },
  {
    "file": "INPUTS.part2.txt",
    "bytes": 828323,
    "sha256": "fa67ced325144ae7f5f79cb2eb93db6f164396c8697fc79feb83a243e90595d1",
    "git_blob": "2ddf76895ebc5ca6b6342448a7835e9af2690e16",
    "genuine": true,
    "full_readback": true
  },
  {
    "file": "INPUTS_TRANSFER.json",
    "bytes": 3189,
    "sha256": "74e9fc139737aea71eeaa1d7831da51c07ea6a2ba35e84e4d105fa7b18730026",
    "git_blob": "119f9b6d1049afb5f424d65944be64bd91eb34f7",
    "genuine": true,
    "full_readback": true
  },
  {
    "file": "INDEPENDENT_REVIEW.json",
    "bytes": 299417,
    "sha256": "1b5d0aef3bd870ba1b3de613f217cc98e2cbf859b1c3f1be58eedb86b204a4e9",
    "git_blob": "a7d945f5b2747e8c3312b2fbe57d2138051a3eaf",
    "genuine": true,
    "full_readback": true
  },
  {
    "file": "EXECUTION.json",
    "bytes": 2545,
    "sha256": "900b6450ff443ca41cdc3a98320eb7bfef92c3f1102ce4b2257e510baf27aaaa",
    "git_blob": "d77a885545da05fe22822442f8f29759f4fead40",
    "genuine": true,
    "full_readback": true
  },
  {
    "file": "REVIEWER_HARNESS_HISTORY.json",
    "bytes": 3272,
    "sha256": "abc0f2d55341d7c2f9c27ca05b225f4858eb5ff146367d66c373ae972b743a58",
    "git_blob": "1b8d65a819b356f97a08d6dbfaa9dd35e40b5e9a",
    "genuine": true,
    "full_readback": true
  }
];
const whole={"bytes":1816242,"sha256":"98e9c37f931461dd80648a944cc671c2da25b3ab7bf917addaae8bb8f6e70c92","git_blob":"b5aa996311760ab01ebbb7bc354b914515863776"};
function pin(s){const b=Buffer.from(s,"utf8");return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};}
function same(a,b,n){for(const k of ["bytes","sha256","git_blob"])if(a[k]!==b[k])throw Error(n+" "+k);}
const files={};
for(const s of specs){const raw=await fs.readFile(path.join(dir,s.file),"utf8");same(pin(raw),s,s.file);files[s.file]=raw;}
const joined=files["INPUTS.part1.txt"]+files["INPUTS.part2.txt"];
same(pin(joined),whole,"complete input join");
const review=new Function(files["review.js"])();
const report=review(JSON.parse(joined));
const raw=JSON.stringify(report,null,2)+"\n";
if(raw!==files["INDEPENDENT_REVIEW.json"])throw Error("Whole independent report differs");
const output=path.join(dir,"REPRODUCED_REVIEW.json");
await fs.writeFile(output,raw,"utf8");
console.log(JSON.stringify({status:"PASS",checks:report.passed,findings:report.findings.length,whole_report:pin(raw),output,native:0,provider_original:0},null,2));
