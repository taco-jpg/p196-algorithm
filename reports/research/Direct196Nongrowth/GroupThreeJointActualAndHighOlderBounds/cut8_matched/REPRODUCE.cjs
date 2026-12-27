"use strict";
const fs=require("fs"),crypto=require("crypto"),path=require("path");
const pins={
  "builder": {
    "bytes": 8889,
    "sha256": "1c348a26506bab603891501714b779a17ccfa9a4ee671dde0d5ddb9721775db6",
    "git_blob": "c3f7459935418f608105ad0616d4fb7c5275cc62",
    "created": true,
    "whole_readback": true
  },
  "input": {
    "bytes": 360332,
    "sha256": "9607dd750179b9da22ef3a1527e6feb6d38d49822df076ef6120fe89093aa808",
    "git_blob": "1123505b5340fca6fe304b37d252d5e75ae544df",
    "created": true,
    "whole_readback": true
  },
  "outputs": {
    "source": {
      "bytes": 14725,
      "sha256": "6e8808d3ac1e852352f6777fb44a6ee41ec533067bb643ebb02ab67a94bbbd27",
      "git_blob": "0e41f3f2581a9eed014068b846087b004d6f0330",
      "path": "GroupThreeCutEightMatchedFollowing.lean.txt"
    },
    "audit": {
      "bytes": 3242,
      "sha256": "1deedb2e95b40b0d35f7b7d5ce6d2892a4a794530c2f0f790222008adb7380f5",
      "git_blob": "147f9d2deab8d1b5c77cc058bef50a7fa142dbf5",
      "path": "ImportedAudit.lean.txt"
    },
    "metadata": {
      "bytes": 6767,
      "sha256": "656c11cc3760931d44ee7d13fd5ef240786c9aa1bd6d20b42b0cb3b68a8f1024",
      "git_blob": "aedf3aa05f8b535be0e793083590e2e63867370f",
      "path": "ENDPOINTS.json"
    },
    "provenance": {
      "bytes": 6028,
      "sha256": "12e88307d4583c5f04a110205aef7d3a7d9df823bed5fadb9da0ae853a553c7a",
      "git_blob": "1dff19c509a84bc93228eef7b80139bfa452bc54",
      "path": "PROVENANCE.json"
    },
    "report": {
      "bytes": 12773,
      "sha256": "ea5c236f85867253b4e1a4e6094f40df8c3735734a85d930d3eb8d937b068cb0",
      "git_blob": "cf6048184d4dec7ba1d396d0a480af107b672a00",
      "path": "AUTHOR_REPORT.json"
    }
  }
};
function readPinned(p,n){const b=fs.readFileSync(p);if(b.length!==n.bytes||crypto.createHash("sha256").update(b).digest("hex")!==n.sha256)throw Error("Pin mismatch "+p);return b.toString("utf8");}
const [builder,input,outdir]=process.argv.slice(2);if(!outdir)throw Error("Usage: node REPRODUCE.cjs BUILD.js INPUTS.json OUTDIR");
const r=new Function(readPinned(builder,pins.builder))()(JSON.parse(readPinned(input,pins.input)));
for(const[k,p]of Object.entries(pins.outputs)){
 const raw=typeof r[k]==="string"?r[k]:JSON.stringify(r[k],null,2)+"\n",b=Buffer.from(raw);
 if(b.length!==p.bytes||crypto.createHash("sha256").update(b).digest("hex")!==p.sha256)throw Error("Output mismatch "+k);
 const dest=path.join(outdir,p.path);fs.mkdirSync(path.dirname(dest),{recursive:true});fs.writeFileSync(dest,b);
}
process.stdout.write(JSON.stringify({whole_outputs_exact:true,checks:r.report.checks,findings:r.report.findings,native:false})+"\n");
