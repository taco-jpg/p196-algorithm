"use strict";
const fs=require("fs"),crypto=require("crypto"),path=require("path");
const pins={
  "builder": {
    "bytes": 12438,
    "sha256": "5fc59d32fc758501e9a0586e66bd36fdf9a94bdacc7cc5786b157e81a2198b7c",
    "git_blob": "752f1fe111b8d150f12a9681ba932f95b270271b",
    "created": true
  },
  "input": {
    "bytes": 367369,
    "sha256": "c891324e122eb3826e07c56ed5a94489ed5d273aea43e427c86adeaa686ae03c",
    "git_blob": "526193ef2850c2957201cd261c07439c43f75f9a",
    "created": true
  },
  "outputs": {
    "source": {
      "bytes": 37469,
      "sha256": "97166f90894d6b87be1264d9282a7268f4ba401e9b947c3e164d9247411f19e9",
      "git_blob": "fc02054faa0d0a9280201e9b058fc6e8b2afb3e7"
    },
    "audit": {
      "bytes": 1628,
      "sha256": "c2d7b989010939a4e29ed9802f668ee73dc75129fb5bc016efdc1d4323e412a3",
      "git_blob": "37e2fd592ec1682127246d42fd3b4a80d9fc29f6"
    },
    "metadata": {
      "bytes": 2523,
      "sha256": "4a9b42299bfd014f14fa2a0dde22ff431b30bd220ee9623a6be31af77195e7a7",
      "git_blob": "18faaee0ed081beaf861a27ac4b8d134a1abe342"
    },
    "provenance": {
      "bytes": 2597,
      "sha256": "9c5b133e7211111420b8a213f7ee90bec6037257027f1bcc2d73cf85a42c2fe8",
      "git_blob": "d058c434e5e4ecc179484fbc365ac93576eacba5"
    },
    "report": {
      "bytes": 12720,
      "sha256": "1e7f1b79855f738d046cdff3bceb4d52bf3613682b74a9b05e6b5b86cb723e9c",
      "git_blob": "c833d848a44d3e3bce1a68cea767e516af0292a0"
    }
  }
};
function readPinned(p,n){const b=fs.readFileSync(p);if(b.length!==n.bytes||crypto.createHash("sha256").update(b).digest("hex")!==n.sha256)throw Error("Pin mismatch "+p);return b.toString("utf8");}
const [builder,input,outdir]=process.argv.slice(2);if(!outdir)throw Error("Usage: node REPRODUCE.cjs BUILD.js INPUTS.json OUTDIR");
const result=new Function(readPinned(builder,pins.builder))()(JSON.parse(readPinned(input,pins.input)));fs.mkdirSync(outdir,{recursive:true});
for(const [k,p] of Object.entries(pins.outputs)){const raw=typeof result[k]==="string"?result[k]:JSON.stringify(result[k],null,2)+"\n";const b=Buffer.from(raw);if(b.length!==p.bytes||crypto.createHash("sha256").update(b).digest("hex")!==p.sha256)throw Error("Output mismatch "+k);fs.writeFileSync(path.join(outdir,k+(k==="source"||k==="audit"?".lean.txt":".json")),b);}
process.stdout.write(JSON.stringify({whole_outputs_exact:true,checks:result.report.checks,findings:result.report.findings})+"\n");
