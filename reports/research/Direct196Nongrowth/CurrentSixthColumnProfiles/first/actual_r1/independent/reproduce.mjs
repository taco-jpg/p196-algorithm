import {readFileSync,writeFileSync} from "node:fs";
import {createHash} from "node:crypto";
const pins={
  "checker": {
    "bytes": 37452,
    "sha256": "379bcf56d16f622b2a2f2721ea2ef46538ef5d6fb860a747f23bfd31599f6579",
    "git_blob": "c37cc11bba3a9e8de2adfaa4811b67584d8c54c7"
  },
  "inputs": {
    "bytes": 1505269,
    "sha256": "86f8f36111555027563c60d0d1c6d850a293204069a80beacc38a3a53f179d9a",
    "git_blob": "3c20ad2c6284121311cc5c1215dbcd40ce95cd4e"
  },
  "report": {
    "bytes": 95581,
    "sha256": "7358ebbb95fde19757b0058c76e3817130b49cc1c84904d543a5dfc17774d4d2",
    "git_blob": "448a775d23f4a55b7fa044173e0f5ddea8c02389"
  }
};
function read(name,key){const b=readFileSync(new URL(name,import.meta.url));const p=pins[key];if(b.length!==p.bytes||createHash("sha256").update(b).digest("hex")!==p.sha256)throw Error("Input pin mismatch: "+name);return b.toString("utf8");}
const code=read("CHECKER.js","checker"),input=JSON.parse(read("INPUTS.json","inputs")),expected=read("REVIEW.json","report");
const actual=JSON.stringify(new Function(code+"\nreturn reviewActualFirstOlderSixthR1;")()(input),null,2)+"\n";
if(actual!==expected)throw Error("Whole report differs");
writeFileSync(new URL("REPRODUCED_REVIEW.json",import.meta.url),actual);
process.stdout.write(JSON.stringify({whole_report_exact:true,checks:253,findings:22,report:pins.report})+"\n");
